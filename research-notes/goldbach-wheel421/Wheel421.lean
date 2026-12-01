import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

/-! A two-sided prime-power filter. The final implication does not prove its lower-bound premise. -/
namespace Wheel421

def mask : ℕ := 1354196074595808852918897326478299571790125403237622461861175186739687907793860067194838260838265809650742682703243328662814724
def keep (x : ℕ) : Bool := mask.testBit (x % 421)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem local_cover : ∀ s : Fin 421, ∃ a : Fin 421,
    keep a.val = true ∧ keep (s.val + 421 - a.val) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem small_powers : ∀ (t : Fin 421) (e : Fin 11),
    2 ≤ e.val → keep (t.val ^ e.val) = false := by decide +kernel

theorem large_exponent {q k : ℕ} (hk : 2 ≤ k) (h : keep (q ^ k) = true) : 11 ≤ k := by
  by_contra! hlt
  have ht := small_powers ⟨q % 421, Nat.mod_lt _ (by decide)⟩ ⟨k,hlt⟩ hk
  change mask.testBit (((q % 421) ^ k) % 421) = false at ht
  change mask.testBit ((q ^ k) % 421) = true at h
  rw [Nat.pow_mod q k 421] at h
  simp [ht] at h

private def w (q : ℕ) : ℕ × ℕ :=
  [(1,2),(74,2),(200,2),(15,3),(3,2),(46,2),(56,7),(65,2),(168,2),(227,3),(12,5)].getD (q/2) (0,0)

private theorem low_table : ∀ i : Fin 23, i.val % 2 = 1 →
    2 ≤ (w i.val).2 ∧ (w i.val).2 < 11 ∧ i.val ≡ (w i.val).1 ^ (w i.val).2 [MOD 421] := by decide +kernel

theorem large_odd_base {q k : ℕ} (ho : Odd q) (hs : keep (q^k) = true) : 23 ≤ q := by
  by_contra! h
  obtain ⟨hd,hlt,he⟩ := low_table ⟨q,h⟩ (Nat.odd_iff.mp ho)
  have h1 : q^k ≡ ((w q).1 ^ (w q).2) ^ k [MOD 421] := Nat.ModEq.pow k he
  rw [← pow_mul, Nat.mul_comm, pow_mul] at h1
  have hh : keep (((w q).1 ^ k) ^ (w q).2) = true := by
    unfold keep at hs ⊢
    exact (congrArg mask.testBit h1).symm.trans hs
  exact (Nat.not_le_of_lt hlt) (large_exponent hd hh)

def decode (s : ℕ × ℕ) := s.1 ^ 11 * s.1.minFac ^ s.2
def bad (B : ℕ) : Finset ℕ := ((Finset.Icc 23 B) ×ˢ (Finset.range 11)).image decode

theorem bad_card (B : ℕ) : (bad B).card ≤ 11 * (B-22) := by
  unfold bad
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Nat.card_Icc, Finset.card_range, Nat.mul_comm]
  have h : B + 1 - 23 = B - 22 := by omega
  rw [h]

theorem encode {q k B n : ℕ} (hq : q.Prime) (hlo : 23 ≤ q) (hk : 11 ≤ k) (hn : q ^ k ≤ n)
    (hB : n < (B + 1)^11) : q ^ k ∈ bad B := by
  let u := k / 11
  let j := q ^ u
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hqj : q ≤ j := by simpa [j] using (Nat.pow_le_pow_right hq.pos hu)
  have hj : 23 ≤ j := hlo.trans hqj
  have hpow : j ^ 11 ≤ n := by
    change (q ^ u)^11 ≤ n
    rw [← Nat.pow_mul]
    exact (Nat.pow_le_pow_right hq.pos (by dsimp [u]; omega)).trans hn
  have hjB : j ≤ B := by
    by_contra! hc
    exact (Nat.not_le_of_lt hB) ((Nat.pow_le_pow_left hc 11).trans hpow)
  have hm := Nat.minFac_prime (show j ≠ 1 by omega)
  have hdvd : j.minFac ∣ q := hm.dvd_of_dvd_pow (m := q) (n := u) (Nat.minFac_dvd j)
  have hmin : j.minFac = q := (hq.eq_one_or_self_of_dvd _ hdvd).resolve_left hm.ne_one
  refine Finset.mem_image.mpr ⟨(j,k%11), Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨hj,hjB⟩, Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩, ?_⟩
  change j^11 * j.minFac^(k%11) = q^k
  rw [hmin]
  change (q ^ u)^11 * q^(k%11) = q^k
  rw [← Nat.pow_mul, ← pow_add]
  congr 1
  dsimp [u]
  omega

theorem nonprime_mem {a B n : ℕ} (ha : IsPrimePow a) (ho : Odd a) (hp : ¬ a.Prime)
    (hs : keep a = true) (hn : a ≤ n) (hB : n < (B+1)^11) : a ∈ bad B := by
  obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff a).mp ha
  have hk1 : k ≠ 1 := by intro h; subst k; exact hp (by simpa using hq)
  exact encode hq (large_odd_base ((Nat.odd_pow_iff (by omega)).mp ho) hs)
    (large_exponent (by omega) hs) hn hB

noncomputable def positions (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n+1)).filter (fun a =>
    Odd a ∧ Odd (n-a) ∧ keep a = true ∧ keep (n-a) = true ∧ IsPrimePow a ∧ IsPrimePow (n-a))

theorem sharp_first :
    (Odd (23^11 : ℕ) ∧ keep (23^11) = true ∧ IsPrimePow (23^11 : ℕ) ∧ ¬ (23^11 : ℕ).Prime) ∧
    ∀ a : ℕ, Odd a → keep a = true → IsPrimePow a → ¬ a.Prime → 23^11 ≤ a := by
  constructor
  · refine ⟨by decide +kernel, by decide +kernel, (isPrimePow_nat_iff _).mpr
      ⟨23,11,by decide,by decide,rfl⟩, ?_⟩
    intro h
    have hh := h.eq_one_or_self_of_dvd 23 (by decide +kernel)
    omega
  · intro a ho hs hy hn
    obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff a).mp hy
    have hk1 : k ≠ 1 := by intro h; subst k; exact hn (by simpa using hq)
    have hb := large_odd_base ((Nat.odd_pow_iff (by omega)).mp ho) hs
    exact (Nat.pow_le_pow_left hb 11).trans (Nat.pow_le_pow_right hq.pos (large_exponent (by omega) hs))

noncomputable def clean (n : ℕ) := (positions n).filter fun a => a.Prime ∧ (n-a).Prime

theorem count_bound {n B : ℕ} (hB : n < (B+1)^11) :
    (positions n).card ≤ (clean n).card + 22*(B-22) := by
  classical
  have sub : positions n ⊆ clean n ∪ (bad B ∪ (bad B).image (n - ·)) := by
    intro a ha
    have hm := ha
    unfold positions at ha
    obtain ⟨ha0,hoa,hob,hr,hs,ht,hu⟩ := Finset.mem_filter.mp ha
    have hle := Finset.mem_range.mp ha0
    by_cases hp : a.Prime
    · by_cases hq : (n-a).Prime
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,hp,hq⟩)
      · apply Finset.mem_union_right
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨n-a,nonprime_mem hu hob hq hs (Nat.sub_le ..) hB,by omega⟩
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (nonprime_mem ht hoa hp hr (by omega) hB))
  have h1 := Finset.card_le_card sub
  have h2 := Finset.card_union_le (bad B) ((bad B).image (n - ·))
  have h3 : ((bad B).image (n - ·)).card ≤ (bad B).card := Finset.card_image_le
  have h4 := bad_card B
  have h5 := Finset.card_union_le (clean n) (bad B ∪ (bad B).image (n - ·))
  omega

theorem extract {n B : ℕ} (hB : n < (B+1)^11) (hc : 22*(B-22) < (positions n).card) :
    ∃ p q : ℕ, Prime p ∧ Prime q ∧ n = p+q := by
  classical
  have h := count_bound hB
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (clean n).card by omega)
  unfold clean at ha
  obtain ⟨hw,hp,hq⟩ := Finset.mem_filter.mp ha
  unfold positions at hw
  have hle := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
  exact ⟨a,n-a,Nat.prime_iff.mp hp,Nat.prime_iff.mp hq,by omega⟩

end Wheel421

import Wheel421
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Congruences at every positive modulus, not equality at a prescribed integer. -/
namespace Wheel421

set_option maxRecDepth 10000 in
private theorem prime421 : Nat.Prime 421 := by decide +kernel

private theorem keep_eq {x y : ℕ} (h : x ≡ y [MOD 421]) : keep x = keep y :=
  congrArg mask.testBit h

private theorem nonzero_residue {x : ℕ} (h : keep x = true) : ¬ x ≡ 0 [MOD 421] := by
  intro h0
  have hk := keep_eq h0
  have hz : keep 0 = false := by decide
  simp [h, hz] at hk

private theorem wheel_pair (n : ℕ) :
    ∃ u v : ℕ, keep u = true ∧ keep v = true ∧ u + v ≡ n [MOD 421] := by
  obtain ⟨u,hu,hv⟩ := local_cover ⟨n % 421,Nat.mod_lt _ (by decide)⟩
  refine ⟨u.val,n % 421 + 421 - u.val,hu,hv,?_⟩
  have hu' := u.isLt
  have h : u.val + (n % 421 + 421 - u.val) = n % 421 + 421 := by omega
  rw [h]; exact (Nat.add_modEq_right (n := 421) (a := n % 421)).trans (Nat.mod_modEq n 421)

private theorem local_units {m n : ℕ} (hm : 0 < m) (hn : Even n) :
    ∃ a b : ℕ, a.Coprime (421*m) ∧ b.Coprime (421*m) ∧ keep a = true ∧ keep b = true ∧
      a+b ≡ n [MOD 421*m] := by
  let M := 421*m
  have hpos : 0 < M := Nat.mul_pos (by decide) hm
  have hd : 421 ∣ M := ⟨m,rfl⟩
  obtain ⟨u,v,hu,hv,huv⟩ := wheel_pair n
  let f := fun l : ℕ => if l = 421 then u else if n % l = 1 then 2 else 1
  have hf (l : ℕ) (hl : l.Prime) : (¬ f l ≡ 0 [MOD l]) ∧ (¬ f l ≡ n [MOD l]) := by
    by_cases h421 : l = 421
    · subst l
      simp only [f,if_true]
      refine ⟨nonzero_residue hu,fun h => nonzero_residue hv ?_⟩
      exact (Nat.ModEq.rfl (a := u)).add_left_cancel (by simpa using huv.trans h.symm)
    · have htwo := hl.two_le
      by_cases h1 : n % l = 1
      · have h2 : n % 2 = 0 := Nat.even_iff.mp hn
        have hlt : 2 < l := by
          by_contra! he
          have he' : l = 2 := by omega
          simp [he',h2] at h1
        simp [f,h421,h1,Nat.ModEq,Nat.mod_eq_of_lt hlt]
      · have hlt : 1 < l := by omega
        simp [f,h421,h1,Nat.ModEq,Nat.mod_eq_of_lt hlt,Ne.symm h1]
  have nz : ∀ l ∈ M.primeFactors, l ≠ 0 := fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero
  have pair : Set.Pairwise (↑M.primeFactors : Set ℕ) (fun x y => x.Coprime y) := by
    intro x hx y hy hxy
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hx) (Nat.prime_of_mem_primeFactors hy)).2 hxy
  obtain ⟨a,ha⟩ := Nat.chineseRemainderOfFinset f id M.primeFactors nz pair
  let b := n + M*a - a
  have hle : a ≤ M*a := by simpa using Nat.mul_le_mul_right a (show 1 ≤ M by omega)
  have hsum : a+b = n+M*a := by dsimp [b]; omega
  have hcong : a+b ≡ n [MOD M] := by rw [hsum]; simp
  have ha_unit : a.Coprime M := Nat.coprime_of_dvd (by
    intro l hl hda hdm
    have h := ha l (hl.mem_primeFactors hdm hpos.ne')
    exact (hf l hl).1 (h.symm.trans (Nat.modEq_zero_iff_dvd.2 hda)))
  have hb_unit : b.Coprime M := Nat.coprime_of_dvd (by
    intro l hl hdb hdm
    have h := ha l (hl.mem_primeFactors hdm hpos.ne')
    have hz : a+b ≡ a [MOD l] := by simpa using (Nat.modEq_zero_iff_dvd.2 hdb).add_left a
    exact (hf l hl).2 (h.symm.trans (hz.symm.trans (hcong.of_dvd hdm))))
  have hau : a ≡ u [MOD 421] := by
    simpa [f] using ha 421 (prime421.mem_primeFactors hd hpos.ne')
  have hbv := hau.add_left_cancel ((hcong.of_dvd hd).trans huv.symm)
  exact ⟨a,b,ha_unit,hb_unit,(keep_eq hau).trans hu,(keep_eq hbv).trans hv,hcong⟩

/-- Every progression containing an even target contains unbounded sums of admitted odd
primes. The first prime can be fixed independently of the lower bound on the second. -/
theorem all_moduli {m n : ℕ} (hm : 0 < m) (hn : Even n) (X : ℕ) :
    ∃ p > X, p.Prime ∧ Odd p ∧ keep p = true ∧
      ∀ Y : ℕ, ∃ q > Y, q.Prime ∧ Odd q ∧ keep q = true ∧ p+q ≡ n [MOD m] := by
  obtain ⟨a,b,ha,hb,hka,hkb,hab⟩ := local_units hm hn
  have hM : 421*m ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by decide) hm)
  have h421 : 421 ∣ 421*m := ⟨m,rfl⟩
  have hmd : m ∣ 421*m := dvd_mul_left _ _
  obtain ⟨p,hp,pp,hpa⟩ := Nat.forall_exists_prime_gt_and_modEq (max 2 X) hM ha
  refine ⟨p,lt_of_le_of_lt (le_max_right ..) hp,pp,pp.odd_of_ne_two (by omega),
    (keep_eq (hpa.of_dvd h421)).trans hka,?_⟩
  intro Y
  obtain ⟨q,hq,pq,hqb⟩ := Nat.forall_exists_prime_gt_and_modEq (max 2 Y) hM hb
  exact ⟨q,lt_of_le_of_lt (le_max_right ..) hq,pq,pq.odd_of_ne_two (by omega),
    (keep_eq (hqb.of_dvd h421)).trans hkb,((hpa.add hqb).trans hab).of_dvd hmd⟩

/-- The same local properties apply even at 4, where no exact admissible pair exists.
This is not a Goldbach counterexample: the ordinary representation is 2+2. -/
theorem no_kept_sum_four : ¬ ∃ p q : ℕ, Odd p ∧ keep p = true ∧ 4 = p+q := by
  rintro ⟨p,q,hp,hk,heq⟩
  have hk' : keep (p^1) = true := by simpa using hk
  have h := large_odd_base hp hk'
  omega

/-- If a positive-modulus approximation also has the right size, it is an equality.
Dirichlet's theorem above supplies lower bounds on the primes, not this upper bound. -/
theorem eq_of_no_wrap {m n t : ℕ} (hn : n < m) (h : t ≡ n [MOD m]) (ht : t < n+m) : t = n :=
  Nat.le_antisymm (h.le_of_lt_add ht) (h.symm.le_of_lt_add (by omega))

private def marked (ds : List ℕ) (x : ℕ) : Bool :=
  ds.any fun d => decide (1 < d ∧ d < x ∧ x % d = 0)

private theorem not_prime_of_mark {ds x} (h : marked ds x = true) : ¬x.Prime := by
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h
  obtain ⟨h1,h2,h3⟩ := of_decide_eq_true hd
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h3) with he | he <;> omega

private theorem small_prime {x : ℕ} (hx : 2 ≤ x) (hB : x ≤ 11002)
    (h : marked (List.range 106) x = false) : x.Prime := by
  by_contra hp
  have hpos : 0 < x := by omega
  have hm := Nat.minFac_prime (n := x) (by omega)
  have hd := Nat.minFac_dvd x
  have hsq := Nat.minFac_sq_le_self hpos hp
  have ht : x.minFac < 106 := by
    by_contra! hh
    have hh' := (Nat.pow_le_pow_left hh 2).trans hsq
    omega
  have hlt : x.minFac < x := lt_of_le_of_ne (Nat.le_of_dvd hpos hd) (fun he => hp (he ▸ hm))
  have bad : marked (List.range 106) x = true := List.any_eq_true.mpr
    ⟨x.minFac,List.mem_range.mpr ht,decide_eq_true ⟨hm.one_lt,hlt,Nat.mod_eq_zero_of_dvd hd⟩⟩
  simp [h] at bad

private def rr (i : Fin 10) : ℕ := [2,54,96,143,154,210,267,323,334,381].get i
private def ds : List ℕ := [2,3,5,7,11,13,17,23,47]

set_option maxRecDepth 10000 in
private theorem relevant : ∀ r : Fin 421, keep r.val = true → keep (11002-r.val) = true →
    ∃ i : Fin 10, rr i = r.val := by decide +kernel

set_option maxRecDepth 10000 in
private theorem missing_table : ∀ i : Fin 10, ∀ j : Fin 27,
    let x := 421*j.val+rr i
    2 ≤ 11002-x → (marked ds x || marked ds (11002-x)) = true := by decide +kernel

/-- A nontrivial even target has an ordinary representation and passes every modular
existence test above, but has no exact representation by two admitted primes. -/
theorem at_11002 :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 11002 = p+q) ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ keep p = true ∧ keep q = true ∧ 11002 = p+q := by
  constructor
  · exact ⟨23,10979,by decide,small_prime (by decide) (by decide) (by decide +kernel),rfl⟩
  · rintro ⟨p,q,hp,hq,hpa,hqb,h⟩
    have hk := (keep_eq (Nat.mod_modEq p 421)).trans hpa
    have hqc : 11002-p%421 ≡ q [MOD 421] := by change (11002-p%421)%421=q%421; omega
    obtain ⟨i,hi⟩ := relevant ⟨p%421,Nat.mod_lt _ (by decide)⟩ hk ((keep_eq hqc).trans hqb)
    change rr i = p%421 at hi
    have hh := missing_table i ⟨p/421,by omega⟩
    change 2 ≤ 11002-(421*(p/421)+rr i) →
        (marked ds (421*(p/421)+rr i) || marked ds (11002-(421*(p/421)+rr i))) = true at hh
    rw [hi,show 421*(p/421)+p%421=p by omega, show 11002-p=q by omega] at hh
    rcases Bool.or_eq_true_iff.mp (hh hq.two_le) with H | H
    · exact not_prime_of_mark H hp
    · exact not_prime_of_mark H hq

/-- A five-bit quotient per residue encodes explicit small prime witnesses. No primality
is trusted from this data: each candidate is checked by bounded trial division. -/
private def exPrime (r : ℕ) : ℕ :=
  let code : ℕ := 7889909109172225234866992608908173472767094500647237970288703351462244776182581351252988651292789118773018810852657369140986467607898280562522182411148926531148125215737850309328190563084579460900570175641856570401130712119649607914977846585105858800915462595355382253023096125098075094092469690936320378046709454060517794622693936813552913419163420892710020409708576701834820475255154642310694229982226688591233125982040823219764428587613702419036721349307092537318911690157860398302331433451798528872693469868048777691874602006596665773921917869430227236446963797137907652051228106127113699662477938963966344192
  421 * ((code >>> (5*r)) % 32) + r

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem ex_table : ∀ r : Fin 421, keep r.val = true →
    let p := exPrime r.val
    2 ≤ p ∧ p ≤ 9547 ∧ p % 2 = 1 ∧ marked (List.range 106) p = false := by decide +kernel

theorem all_classes_occupied (r : Fin 421) (h : keep r.val = true) :
    ∃ p ≤ 9547, p.Prime ∧ Odd p ∧ p ≡ r.val [MOD 421] := by
  obtain ⟨h0,h1,h2,h3⟩ := ex_table r h
  exact ⟨exPrime r.val,h1,small_prime h0 (by omega) h3,Nat.odd_iff.mpr h2,
    by unfold exPrime; exact Nat.ModEq.modulus_mul_add⟩

end Wheel421

import OMAReductions.R_oeis_a366111_R2
import Mathlib

-- Credit: @neurofoo
-- Source: https://oeis.org/A366111 (Sudharsan Rajendiran)
-- The pronic forcing argument is due to @treybeathard-jpg, #260571.
-- Related rectangular exits: @Zihanbubu, #403779.

/-!
# A366111: a missing even integer forces a branching family of omissions

Write T(x) = x(x+1) and U(x) = x(x/2+1) for even x. The least
positive neighbour of T(x) is x. For U(x) the only possible smaller
neighbour would make U(x) pronic. Yet U(x) and U(T(x)) cannot both
be pronic: their odd square roots after multiplying by four and
adding one would violate a consecutive-square bound.

Thus any omitted even x forces two distinct omitted grandchildren:
T(T(x)) and either T(U(x)) or U(T(x)). There are no collisions between
different families, since applying the singleton-list next operation
twice recovers x. All descendants remain multiples of x.

H1 is proved in square_gap. H2, a bound allowing unboundedly many
exceptions on the multiples of each fixed modulus, remains open.
-/

namespace OMA.R_oeis_a366111_R2_H2_R1
open OMA.S_oeis_a366111

def H1 : Prop :=
  ∀ x u v : ℕ, 2 ≤ x → u^2 + 1 = 2 * (x+1)^2 →
    v^2 + 1 ≠ 2 * (x*(x+1)+1)^2

def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → 6 ∣ m → ∃ k n : ℕ,
    ((Finset.range ((m+1)^(4^k))).filter
      (fun y => 2 ≤ y ∧ m ∣ y ∧ y ∉ terms n)).card < 2^k

lemma square_gap : H1 := by
  intro x u v hx hu hv
  have small : u < 2 * (x+1) := by
    by_contra! h
    nlinarith [Nat.mul_self_le_mul_self h]
  have large : 5 * (x+1) < 4 * u := by
    by_contra! h
    nlinarith [Nat.mul_self_le_mul_self h, Nat.mul_self_le_mul_self hx]
  have key : v^2 = (x*u)^2 + 5*x^2 + 4*x + 1 := by
    have t := congrArg (fun z : ℕ => x^2 * z) hu
    change x^2 * (u^2 + 1) = x^2 * (2 * (x+1)^2) at t
    nlinarith only [t, hv]
  have lo : x*u+1 < v := by
    by_contra! h
    nlinarith [Nat.mul_self_le_mul_self h, Nat.mul_le_mul_left x small.le]
  have hi : v < x*u+2 := by
    by_contra! h
    nlinarith [Nat.mul_self_le_mul_self h, Nat.mul_le_mul_left x large.le]
  omega

lemma not_twice (gap : H1) (x : ℕ) (hx : 2 ≤ x) (he : 2 ∣ x)
    (p : ∃ r : ℕ, x*(x/2+1) = r*(r+1)) :
    ¬ ∃ s : ℕ, x*(x+1)*(x*(x+1)/2+1) = s*(s+1) := by
  have convert_eq (z r : ℕ) (hz : 2 ∣ z) (hr : z*(z/2+1) = r*(r+1)) :
      (2*r+1)^2 + 1 = 2*(z+1)^2 := by
    have hd : 2*(z/2) = z := by omega
    have hz' : z * (2*(z/2)) = z*z := congrArg (fun t : ℕ => z*t) hd
    nlinarith only [hr, hz']
  obtain ⟨r, hr⟩ := p
  rintro ⟨s, hs⟩
  exact gap x (2*r+1) (2*s+1) hx (convert_eq x r he hr)
    (convert_eq _ s (dvd_mul_of_dvd_left he _) hs)

/-- A visit to y is witnessed as the head of some prefix, except for 1. -/
lemma visit (y : ℕ) (hy : 2 ≤ y) (n : ℕ) (hm : y ∈ terms n) :
    ∃ i, (terms i).headD 0 = y := by
  induction n with
  | zero =>
    simp [terms] at hm
    exact ⟨0, show 2 = y by omega⟩
  | succ n ih =>
    rw [terms,List.mem_cons] at hm
    rcases hm with e | mem
    · exact ⟨n+1, by rw [terms,List.headD_cons,e]⟩
    · exact ih mem

/-- Both kinds of edges, on an arbitrary list with the parent still unused. -/
lemma least_exit (x b : ℕ) (hx : 2 ≤ x)
    (mode : x = b ∨ (x = 2*b ∧ ¬ ∃ r : ℕ, x*(b+1) = r*(r+1)))
    (l : List ℕ) (head : l.headD 0 = x*(b+1)) (fresh : x ∉ l) :
    OMA.S_oeis_a366111.next l = x := by
  rcases mode with h | ⟨h, missing⟩
  · subst b
    exact OMA.R_oeis_a366111_R2.forced l x hx head fresh
  let y := x*(b+1)
  have hy : y = x*b+x := by unfold y; ring
  have hb : 0 < b := by omega
  have hxb : 2 ≤ x*b := by simpa using Nat.mul_le_mul hx (show 1 ≤ b from hb)
  let S := {r : ℕ | 0 < r ∧ r ∉ l ∧ 1 < ((r : ℤ) - y).natAbs ∧
    ((r : ℤ) - y).natAbs ∣ r*y}
  have hmem : x ∈ S := by
    have d : ((x : ℤ) - y).natAbs = x*b := by omega
    refine ⟨by omega, fresh, by omega, ?_⟩
    rw [d]
    exact ⟨2*(b+1), by unfold y; rw [h]; ring⟩
  unfold OMA.S_oeis_a366111.next
  rw [head]
  change sInf S = x
  refine le_antisymm (Nat.sInf_le hmem) ?_
  generalize eq : sInf S = r
  have hm := Nat.sInf_mem (show S.Nonempty from ⟨x, hmem⟩)
  rw [eq] at hm
  obtain ⟨hr,_,_,dv⟩ := hm
  by_contra! small
  rw [show ((r : ℤ) - y).natAbs = y-r by omega] at dv
  have dd : y-r ∣ r*r := by
    have z := Nat.dvd_sub dv (dvd_mul_left (y-r) r)
    rwa [← Nat.mul_sub, show y-(y-r)=r by omega] at z
  have lim : r*r < 2*(y-r) := by
    have u : x*x = 2*(x*b) := by rw [h]; ring
    have v : r*r < x*x := by nlinarith
    omega
  obtain ⟨j,hj⟩ := dd
  have jp : 0 < j := by
    by_contra! bad
    rw [show j = 0 by omega, mul_zero] at hj
    have := Nat.mul_pos hr hr
    omega
  have je : j = 1 := by
    by_contra bad
    have := Nat.mul_le_mul_left (y-r) (show 2 ≤ j by omega)
    omega
  rw [je,mul_one] at hj
  apply missing
  refine ⟨r, ?_⟩
  change y = r*(r+1)
  rw [Nat.mul_add, mul_one]
  omega

lemma grow {m B x : ℕ} (hm : 2 ≤ x ∧ m ∣ x ∧ x < B ∧ ∀ n, x ∉ terms n)
    (b : ℕ) (mode : x = b ∨ (x = 2*b ∧ ¬ ∃ r : ℕ, x*(b+1) = r*(r+1))) :
    let y := x*(b+1)
    (2 ≤ y ∧ m ∣ y ∧ y < B^2 ∧ ∀ n, y ∉ terms n) ∧ OMA.S_oeis_a366111.next [y] = x := by
  obtain ⟨hx, hd, hB, hmiss⟩ := hm
  let y := x*(b+1)
  have hb : 1 ≤ b ∧ b ≤ x := by rcases mode with h|⟨h,_⟩ <;> omega
  have hxy : x < y := by unfold y; nlinarith [hb.1]
  have bound : y < B^2 := by
    unfold y
    have hmul := Nat.mul_le_mul_left x (show b+1 ≤ B by omega)
    have hlt := Nat.mul_lt_mul_of_pos_right hB (show 0 < B by omega)
    rw [sq]
    omega
  refine ⟨⟨by change 2 ≤ y; omega, dvd_mul_of_dvd_left hd _, bound, ?_⟩, ?_⟩
  · intro n hn
    obtain ⟨i, hi⟩ := visit y (by omega) n hn
    apply hmiss (i+1)
    rw [terms,least_exit x b hx mode _ hi (hmiss i)]
    exact List.mem_cons_self
  · exact least_exit x b hx mode [y] rfl (by simp [hxy.ne])

lemma children (gap : H1) {m B x : ℕ} (even : 2 ∣ m)
    (hm : 2 ≤ x ∧ m ∣ x ∧ x < B ∧ ∀ n, x ∉ terms n) :
    let Q := fun y : ℕ => 2 ≤ y ∧ m ∣ y ∧ y < B^4 ∧ ∀ n, y ∉ terms n
    let P := fun y : ℕ => OMA.S_oeis_a366111.next [OMA.S_oeis_a366111.next [y]]
    ∃ a b : ℕ, a ≠ b ∧ Q a ∧ Q b ∧ P a = x ∧ P b = x := by
  let t := x*(x+1)
  have he := dvd_trans even hm.2.1
  have ht : 2 ∣ t := dvd_mul_of_dvd_left he _
  have pow : B^4 = (B^2)^2 := by ring
  rw [pow]
  obtain ⟨mt, pt⟩ := grow hm x (.inl rfl)
  obtain ⟨mtt, ptt⟩ := grow mt t (.inl rfl)
  by_cases p : ∃ r : ℕ, x*(x/2+1) = r*(r+1)
  · have no : ¬ ∃ s : ℕ, t*(t/2+1) = s*(s+1) := not_twice gap x hm.1 he p
    obtain ⟨hUT, pUT⟩ := grow mt (t/2) (.inr ⟨show t = 2*(t/2) by omega,no⟩)
    refine ⟨t*(t+1), t*(t/2+1), fun e => no ⟨t,e.symm⟩, mtt, hUT, ?_, ?_⟩
    · exact (congrArg (fun z => OMA.S_oeis_a366111.next [z]) ptt).trans pt
    · exact (congrArg (fun z => OMA.S_oeis_a366111.next [z]) pUT).trans pt
  · let u := x*(x/2+1)
    obtain ⟨mu, pu⟩ := grow hm (x/2) (.inr ⟨by omega,p⟩)
    obtain ⟨mtu, ptu⟩ := grow mu u (.inl rfl)
    refine ⟨t*(t+1), u*(u+1), ?_, mtt, mtu, ?_, ?_⟩
    · intro e
      have etu := congrArg (fun z => OMA.S_oeis_a366111.next [z]) e
      exact p ⟨x, ptu.symm.trans (etu.symm.trans ptt)⟩
    · exact (congrArg (fun z => OMA.S_oeis_a366111.next [z]) ptt).trans pt
    · exact (congrArg (fun z => OMA.S_oeis_a366111.next [z]) ptu).trans pu

/-- The common recovery map keeps the new families disjoint. -/
lemma twice (S : Finset ℕ) (P : ℕ → ℕ) (Q : ℕ → Prop)
    (supply : ∀ x ∈ S, ∃ a b : ℕ, a ≠ b ∧ Q a ∧ Q b ∧ P a = x ∧ P b = x) :
    ∃ R : Finset ℕ, R.card = 2*S.card ∧ ∀ y ∈ R, Q y ∧ P y ∈ S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨a,b,hab,ha,hb,ea,eb⟩ := supply x (Finset.mem_insert_self _ _)
    obtain ⟨R, hR, h⟩ := ih (fun z hz => supply z (Finset.mem_insert.mpr (.inr hz)))
    have na : a ∉ R := fun e => hx (by rw [← ea]; exact (h a e).2)
    have nb : b ∉ R := fun e => hx (by rw [← eb]; exact (h b e).2)
    have ni : a ∉ insert b R := by simp [hab, na]
    refine ⟨insert a (insert b R), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ni, Finset.card_insert_of_notMem nb,
        Finset.card_insert_of_notMem hx, hR]
      omega
    · intro y hy
      rw [Finset.mem_insert, Finset.mem_insert] at hy
      rcases hy with rfl | rfl | hy
      · exact ⟨ha, by simp [ea]⟩
      · exact ⟨hb, by simp [eb]⟩
      · exact ⟨(h y hy).1, Finset.mem_insert.mpr (.inr (h y hy).2)⟩

lemma omissions (gap : H1) (m : ℕ) (hm : 2 ≤ m) (he : 2 ∣ m)
    (miss : ∀ n, m ∉ terms n) (k : ℕ) :
    ∃ S : Finset ℕ, S.card = 2^k ∧
      ∀ x ∈ S, 2 ≤ x ∧ m ∣ x ∧ x < (m+1)^(4^k) ∧ ∀ n, x ∉ terms n := by
  induction k with
  | zero =>
    refine ⟨{m}, by simp, ?_⟩
    intro x hx
    obtain rfl := Finset.mem_singleton.mp hx
    exact ⟨hm, dvd_refl _, by simp, miss⟩
  | succ k ih =>
    obtain ⟨S, hc, hs⟩ := ih
    let P := fun y : ℕ => OMA.S_oeis_a366111.next [OMA.S_oeis_a366111.next [y]]
    let B := (m+1)^(4^k)
    let Q := fun y : ℕ => 2 ≤ y ∧ m ∣ y ∧ y < B^4 ∧ ∀ n, y ∉ terms n
    obtain ⟨R, hr, ht⟩ := twice S P Q (fun x hx => children gap he (hs x hx))
    refine ⟨R, by rw [hr,hc,pow_succ' 2 k], ?_⟩
    intro y hy
    rw [pow_succ 4 k,pow_mul]
    exact (ht y hy).1

theorem main : H1 → H2 → OMA.R_oeis_a366111_R2.H2 := by
  intro gap few
  refine ⟨2, ?_⟩
  intro x hx h6
  let m := x*(x+1)
  have hm : 2 ≤ m := by unfold m; nlinarith
  have hd : 6 ∣ m := dvd_mul_of_dvd_left h6 _
  obtain ⟨k,n,hk⟩ := few m hm hd
  by_contra bad
  have miss : ∀ i, m ∉ terms i := fun i hi => bad ⟨i,hi⟩
  obtain ⟨S,hc,hs⟩ := omissions gap m hm (dvd_trans (by decide : 2 ∣ 6) hd) miss k
  apply (not_le_of_gt hk)
  rw [← hc]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨lo,dv,hi,absent⟩ := hs y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,lo,dv,absent n⟩

end OMA.R_oeis_a366111_R2_H2_R1

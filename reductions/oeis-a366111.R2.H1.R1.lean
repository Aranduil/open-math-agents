import OMAReductions.R_oeis_a366111_R2
import Mathlib

/-!
# A necessary family of earlier exits for a stop
Credit: @Zihanbubu. Source: https://oeis.org/A366111.
The maximal neighbor argument is from @treybeathard-jpg's R2.
Board note 3212253 by @RodimusGPT discusses the difficulty with
freshness after a pronic descent. Instead of looking beyond the
maximum neighbor, look backwards at what happened on the first
visit to each smaller upper neighbor. In particular a prime stop
is impossible. H1 is proved below. H2 concerns only the sizes of
positive exits from rectangular multiples and allows zero exits.
-/

namespace OMA.R_oeis_a366111_R2_H1_R1
open OMA.S_oeis_a366111
private lemma early (n : ℕ) : 1 ∈ terms n ∧ 2 ∈ terms n := by
  induction n with
  | zero => simp [terms]
  | succ n ih => rw [terms]; exact ⟨List.mem_cons_of_mem _ ih.1, List.mem_cons_of_mem _ ih.2⟩

private lemma chosen (l : List ℕ) (x : ℕ)
    (h : OMA.S_oeis_a366111.next l = x) (hp : 0 < x) : x ∉ l := by
  let S := {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < ((k : ℤ) - l.headD 0).natAbs ∧
    ((k : ℤ) - l.headD 0).natAbs ∣ k * l.headD 0}
  change sInf S = x at h
  have hn : S.Nonempty := by
    by_contra e
    rw [Set.not_nonempty_iff_eq_empty.mp e, Nat.sInf_empty] at h
    omega
  exact h ▸ (Nat.sInf_mem hn).2.1

private lemma prior (n x y : ℕ) (hp : 0 < x) (hx : x ∉ terms n) (hy : y ∈ terms n)
    (last : (terms n).headD 0 ≠ y) (big : x+1 < y) (dvd : y-x ∣ x*y) :
    ∃ k < n, (terms k).headD 0 = y ∧
      ∃ r, OMA.S_oeis_a366111.next (terms k) = r ∧
        2 < r ∧ r < x ∧ y-r ∣ r*y := by
  induction n with
  | zero =>
    simp [terms] at hy hx
    omega
  | succ n ih =>
    rw [terms,List.mem_cons] at hx hy
    rw [terms,List.headD_cons] at last
    have hm := hy.resolve_left (Ne.symm last)
    have hn : x ∉ terms n := fun e => hx (.inr e)
    by_cases he : (terms n).headD 0 = y
    · let S := {k : ℕ | 0 < k ∧ k ∉ terms n ∧ 1 < ((k : ℤ) - (terms n).headD 0).natAbs ∧
        ((k : ℤ) - (terms n).headD 0).natAbs ∣ k * (terms n).headD 0}
      have elt : x ∈ S := by
        have e : ((x : ℤ) - (terms n).headD 0).natAbs = y-x := by omega
        refine ⟨?_,hn,?_,?_⟩
        · exact hp
        · omega
        · rwa [e,he]
      let r := OMA.S_oeis_a366111.next (terms n)
      have hr : r ∈ S := Nat.sInf_mem ⟨x,elt⟩
      have le : r ≤ x := Nat.sInf_le elt
      have lt : r < x := lt_of_le_of_ne le (fun e => hx (.inl e.symm))
      have three : 2 < r := by
        have pr := hr.1
        have a : r ≠ 1 := fun e => hr.2.1 (e.symm ▸ (early n).1)
        have b : r ≠ 2 := fun e => hr.2.1 (e.symm ▸ (early n).2)
        omega
      refine ⟨n,by omega,he,r,rfl,three,lt,?_⟩
      have e : ((r : ℤ) - (terms n).headD 0).natAbs = y-r := by omega
      have u := hr.2.2.2
      rwa [e,he] at u
    · obtain ⟨k,hk,t⟩ := ih hn hm he
      exact ⟨k,by omega,t⟩

private lemma no_prime_exit {x r : ℕ} (p : x.Prime) (hr : 2 < r)
    (lt : r < x) (h : 2*x-r ∣ r*(2*x)) : False := by
  have co : (2*x-r).Coprime x := by
    apply Nat.Coprime.symm
    apply p.coprime_iff_not_dvd.mpr
    intro hd
    have u : x ∣ r := (Nat.dvd_sub_iff_right (by omega) (dvd_mul_left x 2)).mp hd
    exact (not_le_of_gt lt) (Nat.le_of_dvd (by omega) u)
  rw [← mul_assoc] at h
  have f := co.dvd_of_dvd_mul_right h
  have g : 2*x-r ∣ (2*x-r)*2 + r*2 := dvd_add (dvd_mul_right _ _) f
  rw [show (2*x-r)*2 + r*2 = 4*x by omega] at g
  have := Nat.le_of_dvd (by decide : 0 < 4) (co.dvd_of_dvd_mul_right g)
  omega

def H1 : Prop :=
  ∀ n x : ℕ, 2 ≤ x → (terms n).headD 0 = x*(x+1) →
    OMA.S_oeis_a366111.next (terms n) = x →
    OMA.S_oeis_a366111.next (terms (n+1)) = 0 →
    ¬ x.Prime ∧ ∀ y : ℕ, x+1 < y → y < x*(x+1) → y-x ∣ x*y →
      ∃ k < n, (terms k).headD 0 = y ∧
        ∃ r, OMA.S_oeis_a366111.next (terms k) = r ∧
          2 < r ∧ r < x ∧ y-r ∣ r*y

def H2 : Prop :=
  ∀ a b n : ℕ, 2 ≤ a → a ≤ b →
    (terms n).headD 0 = a*b*(b+1) →
    0 < OMA.S_oeis_a366111.next (terms n) →
    a*b ≤ OMA.S_oeis_a366111.next (terms n)

theorem tally : H1 := by
  intro n x hx head step stop
  have h := chosen _ x step (by omega)
  have ob (y : ℕ) (big : x+1 < y) (small : y < x*(x+1)) (dv : y-x ∣ x*y) :
      ∃ k < n, (terms k).headD 0 = y ∧
        ∃ r, OMA.S_oeis_a366111.next (terms k) = r ∧
          2 < r ∧ r < x ∧ y-r ∣ r*y := by
    apply prior n x y (by omega) h _ (by omega) big dv
    by_contra hn
    rw [terms,step] at stop
    let S := {q : ℕ | 0 < q ∧ q ∉ x :: terms n ∧ 1 < ((q : ℤ) - x).natAbs ∧
      ((q : ℤ) - x).natAbs ∣ q*x}
    have hy : y ∈ S := by
      have e : ((y : ℤ) - x).natAbs = y-x := by omega
      refine ⟨by omega,by simp [hn, show y ≠ x by omega],by omega,?_⟩
      rwa [e,mul_comm y x]
    have pos : 0 < sInf S := (Nat.sInf_mem (s := S) ⟨y,hy⟩).1
    change sInf S = 0 at stop
    omega
  refine ⟨?_,ob⟩
  intro p
  obtain ⟨k,_,_,r,_,hr,lt,dv⟩ := ob (2*x) (by omega) (by nlinarith)
    (by rw [show 2*x-x=x by omega]; exact dvd_mul_right _ _)
  exact no_prime_exit p hr lt dv

theorem main : H1 → H2 → OMA.R_oeis_a366111_R2.H1 := by
  intro h bnd n x hx he hs
  by_contra bad
  obtain ⟨hp,exit⟩ := h n x hx he hs (by omega)
  obtain ⟨p,⟨q,hq⟩,h2,hl⟩ := (Nat.not_prime_iff_exists_dvd_lt hx).mp hp
  have q2 : 2 ≤ q := by
    by_contra e
    have := Nat.mul_le_mul_left p (show q ≤ 1 by omega)
    nlinarith
  have split : ∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ x = a*b := by
    rcases le_total p q with u|u
    · exact ⟨p,q,h2,u,hq⟩
    · exact ⟨q,p,q2,u,hq.trans (mul_comm _ _)⟩
  obtain ⟨a,b,ha,hab,e⟩ := split
  have hb : b < x := by nlinarith
  have u : x+1 < x*(b+1) := by nlinarith
  have v : x*(b+1) < x*(x+1) := by nlinarith
  have d : x*(b+1)-x ∣ x*(x*(b+1)) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel, e]
    exact ⟨a*(b+1),by ring⟩
  obtain ⟨k,_,hk,r,hr,hr',lt,_⟩ := exit _ u v d
  have lim := bnd a b k ha hab (by rw [← e]; exact hk) (by omega)
  omega

end OMA.R_oeis_a366111_R2_H1_R1

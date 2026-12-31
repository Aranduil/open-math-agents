import OMAStatements.S_oeis_a401046

/-!
A401046 via simultaneous prime powers. Write t=k+2. For 3 ∤ t,
both 2t²-3 and 2t²+3 are 2 mod 3. Thus neither can be a square.
Any prime power among them which is not prime has exponent at least
three. H2 adapts the counting argument of #415062 to this cubic
cutoff. In a block of length X³, only O(X² log X) indices are lost.
H1, a lower bound on simultaneous prime powers, remains open.
-/

namespace OMA.R_oeis_a401046_R2
open Finset

def H1 : Prop :=
  ∀ B : ℕ, ∃ X : ℕ, B < X ∧ ∃ A : Finset ℕ,
    2*(4*X^2)*(Nat.log 2 ((4*X^2)^3)+1) < A.card ∧
    ∀ k ∈ A, X^3 ≤ k ∧ k < 2*X^3 ∧ ¬ 3 ∣ k+2 ∧
      ∀ i : Fin 2, ∃ p e : ℕ, p.Prime ∧ 0 < e ∧
        2*k^2 + 8*k + 5 + 6*i.val = p^e

def H2 : Prop :=
  ∀ (f : Fin 2 → ℕ → ℕ) (A : Finset ℕ) (R : ℕ),
    (∀ i, Function.Injective (f i)) →
    (∀ k ∈ A, ∃ (i : Fin 2) (p e : ℕ), 2 ≤ p ∧ 3 ≤ e ∧
      f i k = p^e ∧ p^e ≤ R^3) →
    A.card ≤ 2*R*(Nat.log 2 (R^3)+1)

theorem H2_holds : H2 := by
  intro f A R inj bad
  classical
  choose! i p e hp he eq le using bad
  let boxes := (univ (α:=Fin 2) ×ˢ Icc 1 R) ×ˢ range (Nat.log 2 (R^3)+1)
  have h : A.card ≤ boxes.card := by
    apply card_le_card_of_injOn (fun k => ((i k,p k),e k))
    · intro k hk
      have b := (Nat.pow_le_pow_right (by have := hp k hk; omega : 0 < p k) (he k hk)).trans (le k hk)
      have l := Nat.le_log_of_pow_le (by decide : 1 < 2)
        ((Nat.pow_le_pow_left (hp k hk) (e k)).trans (le k hk))
      change ((i k,p k),e k) ∈ boxes
      simp only [boxes, mem_product, mem_univ, mem_Icc, mem_range, true_and]
      exact ⟨⟨by have := hp k hk; omega, by by_contra! gt; exact (not_lt_of_ge b) (by gcongr)⟩,by omega⟩
    · intro k hk m hm h
      simp only [Prod.mk.injEq] at h
      apply inj (i k)
      rw [eq k hk, h.1.1, h.1.2, h.2, eq m hm]
  simpa [boxes, Nat.card_Icc] using h


private theorem noSquare (k p : ℕ) (h : ¬ 3 ∣ k+2) (i : Fin 2) :
    2*k^2 + 8*k + 5 + 6*i.val ≠ p^2 := by
  intro eq
  have r := congrArg (fun x : ℕ => x % 3) eq
  have hk : (k+2)%3 ≠ 0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
  rw [Nat.add_mod] at hk
  change (2*k^2 + 8*k + 5 + 6*i.val)%3 = (p^2)%3 at r
  generalize hq : i.val = q at r
  have rr : (2*(k%3)^2 + 8*(k%3) + 5)%3 = (p%3)^2%3 := by
    simpa [Nat.ModEq, Nat.mod_add_div] using (show (2*(k%3)^2 + 8*(k%3) + 5) ≡ (p%3)^2 [MOD 3] from by
      calc
        _ ≡ 2*k^2 + 8*k + 5 + 6*q [MOD 3] := by
          have z : k%3 ≡ k [MOD 3] := Nat.mod_mod k 3
          simpa using ((((z.pow 2).mul_left 2).add (z.mul_left 8)).add_right 5).add
            (show 0 ≡ 6*q [MOD 3] from (Nat.modEq_zero_iff_dvd.mpr (by omega : 3 ∣ 6*q)).symm)
        _ ≡ p^2 [MOD 3] := r
        _ ≡ _ [MOD 3] := ((show p%3 ≡ p [MOD 3] from Nat.mod_mod p 3).pow 2).symm)
  have a := Nat.mod_lt k (by decide : 0 < 3)
  have b := Nat.mod_lt p (by decide : 0 < 3)
  interval_cases k % 3 <;> interval_cases p % 3 <;> (try norm_num at rr) <;> norm_num at hk

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401046.main := by
  intro many upper
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨X,gt,A,large,good⟩ := many B
  let f := fun (i : Fin 2) (k : ℕ) => 2*k^2 + 8*k + 5 + 6*i.val
  have inj (i) : Function.Injective (f i) := by
    apply StrictMono.injective
    intro x y xy
    dsimp [f]
    gcongr
  have witness : ∃ k ∈ A, ∀ i, (f i k).Prime := by
    by_contra! no
    apply large.not_ge
    apply upper f A (4*X^2) inj
    intro k hk
    obtain ⟨i,fail⟩ := no k hk
    obtain ⟨lo,hi,mod,powers⟩ := good k hk
    obtain ⟨p,e,pr,pos,eq⟩ := powers i
    change f i k = p^e at eq
    have three : 3 ≤ e := by
      by_contra! lt
      interval_cases e
      · rw [eq,pow_one] at fail
        exact fail pr
      · exact noSquare k p mod i eq
    refine ⟨i,p,e,pr.two_le,three,eq,?_⟩
    rw [← eq]
    dsimp [f]
    have one : 1 ≤ X^3 := Nat.one_le_pow _ _ (by omega)
    have sq : k^2 ≤ (2*X^3)^2 := by gcongr
    nlinarith [i.isLt, Nat.mul_le_mul_left (X^3) one]
  obtain ⟨k,hk,pr⟩ := witness
  have first := pr 0
  have second := pr 1
  norm_num [f] at first second
  refine ⟨(2*(k+2))^2, ⟨2*(k+2),2*k^2+8*k+5,rfl,by ring,first,second⟩,?_⟩
  have lo := (good k hk).1
  have le : X ≤ X^3 := Nat.le_self_pow (by decide) X
  nlinarith

end OMA.R_oeis_a401046_R2

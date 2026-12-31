import OMAStatements.S_oeis_a144247
import Mathlib

/-
# A144247. At most one survivor of a prefix test per cell

Credit: @retiredrats
Source: https://oeis.org/A144247

Separate the two signs. Split exponents into consecutive blocks
of length 2175572200000000, and within each block fix the residue
mod 50000000. This leaves 43511444 possible exponents. The residue
determines nine required leading digits. Even allowing a slack
of 10 at each endpoint, at most one exponent in this cell can
hit that window. A nonempty cell thus needs just one witness of
failure of primality or palindromicity. This last step is open.
-/

namespace OMA.R_oeis_a144247_R2

/-- Within one residue class mod 50000000 a fixed nine-digit
window cannot be hit twice less than 2175572200000000 apart.
The estimates allow perturbations by 10 in both directions. -/
def H1 : Prop :=
  ∀ k l d e a : ℕ, k < l → l < k+2175572200000000 →
    k%50000000 = l%50000000 → 100000000 ≤ a → 2 ≤ d → 2 ≤ e →
    a*10^d ≤ 11^k+10 → 11^k ≤ (a+1)*10^d+10 →
    a*10^e ≤ 11^l+10 → 11^l ≤ (a+1)*10^e+10 → False

/-- The residue and sign alone determine a necessary leading window.
Padding before reversal is essential when the suffix starts with zeros. -/
def H2 : Prop :=
  ∀ (k : ℕ) (s : Bool), 12 ≤ k →
    let p := if s then 11^k+10 else 11^k-10
    let x := 11^(k%50000000)%1000000000
    let z := if s then (x+10)%1000000000 else (x+999999990)%1000000000
    let a := Nat.ofDigits 10 (Nat.digitsAppend 10 9 z).reverse
    (Nat.digits 10 p).reverse = Nat.digits 10 p →
      100000000 ≤ a ∧ ∃ d : ℕ, 2 ≤ d ∧ a*10^d ≤ 11^k+10 ∧ 11^k ≤ (a+1)*10^d+10

/-- In each nonempty cell, find one hit that is either nonprime
or fails the full palindrome test. The spacing bound makes the hit unique. -/
def H3 : Prop :=
  ∀ (s : Bool) (r b : ℕ), r < 50000000 →
    let x := 11^r%1000000000
    let z := if s then (x+10)%1000000000 else (x+999999990)%1000000000
    let a := Nat.ofDigits 10 (Nat.digitsAppend 10 9 z).reverse
    let hit := fun k : ℕ => 12 ≤ k ∧ k%50000000 = r ∧ k/2175572200000000 = b ∧
      ∃ d : ℕ, 2 ≤ d ∧ a*10^d ≤ 11^k+10 ∧ 11^k ≤ (a+1)*10^d+10
    100000000 ≤ a → (∃ k, hit k) →
      ∃ k, hit k ∧
        let p := if s then 11^k+10 else 11^k-10
        (¬p.Prime ∨ (Nat.digits 10 p).reverse ≠ Nat.digits 10 p)

lemma unique (sep : H1) {k l a : ℕ}
    (modEq : k%50000000 = l%50000000) (block : k/2175572200000000 = l/2175572200000000)
    (ha : 100000000 ≤ a)
    (hk : ∃ d : ℕ, 2 ≤ d ∧ a*10^d ≤ 11^k+10 ∧ 11^k ≤ (a+1)*10^d+10)
    (hl : ∃ e : ℕ, 2 ≤ e ∧ a*10^e ≤ 11^l+10 ∧ 11^l ≤ (a+1)*10^e+10) :
    k = l := by
  obtain ⟨d,hd,x,y⟩ := hk
  obtain ⟨e,he,u,v⟩ := hl
  rcases lt_trichotomy k l with lt|eq|gt
  · exact (sep k l d e a lt (by omega) modEq ha hd he x y u v).elim
  · exact eq
  · exact (sep l k e d a gt (by omega) modEq.symm ha he hd u v x y).elim

set_option maxRecDepth 4000 in
lemma initial : ∀ k : Fin 12, 1 ≤ k.val → ∀ s : Bool,
    let p := if s then 11^k.val+10 else 11^k.val-10
    (Nat.digits 10 p).reverse = Nat.digits 10 p → p = 131 ∨ ¬p.Prime := by
  decide +kernel

lemma signed (sep : H1) (digits : H2) (exclude : H3) (k : ℕ) (one : 1 ≤ k) (s : Bool) :
    let p := if s then 11^k+10 else 11^k-10
    p.Prime → (Nat.digits 10 p).reverse = Nat.digits 10 p → p = 131 := by
  intro p prime pal
  by_cases small : k < 12
  · exact (initial ⟨k,small⟩ one s pal).resolve_right (fun h => h prime)
  have large : 12 ≤ k := by omega
  obtain ⟨ha,hk⟩ := digits k s large pal
  obtain ⟨l,⟨_,rem,blk,hl⟩,reject⟩ :=
    exclude s (k%50000000) (k/2175572200000000) (Nat.mod_lt _ (by decide)) ha
      ⟨k,large,rfl,rfl,hk⟩
  have eq := unique sep rem blk ha hl hk
  subst l
  exact (reject.elim (fun h => h prime) (fun h => h pal)).elim

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a144247.main := by
  intro sep digits exclude p hp pal
  simp only [OMA.S_oeis_a144247.S,Set.mem_ofPred_eq] at hp
  obtain ⟨prime,k,one,minus|plus⟩ := hp
  · subst p
    exact signed sep digits exclude k one false prime pal
  · subst p
    exact signed sep digits exclude k one true prime pal

end OMA.R_oeis_a144247_R2

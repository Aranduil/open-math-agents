import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.PrimeCounting

-- Scott Patterson with OpenAI Codex. Adapted from SunSelection, SunPrefer,
-- SunRest and SunRescale at 5cb1ddc. Split by the most expensive occupied
-- site after breaking valuation ties in favor of central positions.
open Finset
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H3_R1

theorem choose_max {k : ℕ} (r : ℕ) (hk : 0 < k) : ∃ J : ℕ → Fin k, ∀ p : ℕ, ∀ i : Fin k, (r+i.val).factorization p ≤ (r+(J p).val).factorization p := by
  have n : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,mem_univ _⟩
  have ex (p : ℕ) : ∃ j : Fin k, ∀ i : Fin k,
      (r+i.val).factorization p ≤ (r+j.val).factorization p := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i : Fin k => (r+i.val).factorization p) n
    exact ⟨j,fun i => hj i (mem_univ _)⟩
  exact ⟨fun p => (ex p).choose, fun p => (ex p).choose_spec⟩

theorem prefer {k : ℕ} (r : ℕ) (f : ℕ → ℕ) (pk : 0 < k) :
    ∃ J : ℕ → Fin k, (∀ p : ℕ, ∀ i : Fin k, (r+i.val).factorization p ≤ (r+(J p).val).factorization p) ∧ (∀ p : ℕ, ∀ i : Fin k, f i.val < f (J p).val → (r+i.val).factorization p < (r+(J p).val).factorization p) := by
  obtain ⟨B,hB⟩ := choose_max r pk
  let x := fun p (i : Fin k) => (r+i.val).factorization p
  have ex (p : ℕ) : ∃ j : Fin k,
      (∀ i, x p i ≤ x p j) ∧ (∀ i : Fin k, f i.val < f j.val → x p i < x p j) := by
    let U := univ.filter (fun i => x p i = x p (B p))
    have ne : U.Nonempty := ⟨B p,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    obtain ⟨j,hj,least⟩ := exists_min_image U (fun i => f i.val) ne
    have eq := (mem_filter.mp hj).2
    have h (i) : x p i ≤ x p j := (hB p i).trans eq.ge
    refine ⟨j,h,fun i l => lt_of_le_of_ne (h i) ?_⟩
    intro e
    exact l.not_ge (least i (mem_filter.mpr ⟨mem_univ _,e.trans eq⟩))
  exact ⟨fun p => (ex p).choose,fun p => (ex p).choose_spec.1,
    fun p => (ex p).choose_spec.2⟩

theorem begin_at {k n S : ℕ} (hk : 3 ≤ k) (hn : k.factorial ≤ n)
    (ps : 0 < S) (lim : S ≤ (k-1).factorial) :
    ∃ r : ℕ, 0 < r ∧ 1*(2*r+(k-1))*S ≤ 2*1*n+1*S ∧ 2*1*n ≤ 1*(2*r+(k-1))*S+1*S := by
  have h : k*(k-1).factorial = k.factorial := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using (Nat.factorial_succ (k-1)).symm
  have bound := (Nat.mul_le_mul_left k lim).trans (h.le.trans hn)
  let r := (2*n+S-(k-1)*S)/(2*S)
  have h2 : 0 < 2*S := by omega
  have hx : (k-1)*S + S = k*S := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have he := Nat.mod_add_div (2*n+S-(k-1)*S) (2*S)
  have ht := Nat.mod_lt (2*n+S-(k-1)*S) h2
  change _ + 2*S*r = _ at he
  have p : 0 < r := (Nat.le_div_iff_mul_le h2).mpr (by omega)
  rw [show 2*S*r = 2*r*S by ring] at he
  refine ⟨r,p,?_⟩
  simp only [one_mul,mul_one,Nat.add_mul]
  constructor <;> omega

def H1 : Prop :=
  let k : ℕ := 21
  let S : ℕ := 34359738368
  let f := fun x : ℕ => (2*x-(k-1))+((k-1)-2*x)
  ∀ n r : ℕ, ∀ J : ℕ → Fin k, ∀ t : Fin k, k.factorial ≤ n → 0 < r →
    (1*(2*r+(k-1))*S ≤ 2*1*n+1*S ∧ 2*1*n ≤ 1*(2*r+(k-1))*S+1*S) →
    (∀ p : ℕ, ∀ i : Fin k, (r+i.val).factorization p ≤ (r+(J p).val).factorization p) →
    (∀ p : ℕ, ∀ i : Fin k, f i.val < f (J p).val → (r+i.val).factorization p < (r+(J p).val).factorization p) →
    (let A := k.primesBelow.image J
     let pay := fun i : Fin k => ∏ p ∈ k.primesBelow with J p = i,
       p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p
     t ∈ A ∧ ∀ j ∈ A, pay j ≤ pay t) →
    0 ≤ t.val → t.val < 5 →
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i ∧ (a i ∣ i.val.factorial * (k-1-i.val).factorial ∨
        (a i ∣ Nat.lcm (Nat.gcd (k-1).factorial (k.factorial / (Icc 1 (k/2)).lcm id))
          (i.val.factorial * (k-1-i.val).factorial) ∧
        ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
          (r+i.val).factorization p ≤ (r+j.val).factorization p) ∨
        (50 ≤ k ∧ a i ∣ Nat.gcd (k-1).factorial (∏ j ∈ univ.erase i, (r+j.val))))) ∧
      (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
        (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) ∧
      (∑ i, a i) ≤ (k-1).factorial ∧
      (∑ i, a i)*r + (∑ i, a i*i.val) = n

def H2 : Prop :=
  let k : ℕ := 21
  let S : ℕ := 34359738368
  let f := fun x : ℕ => (2*x-(k-1))+((k-1)-2*x)
  ∀ n r : ℕ, ∀ J : ℕ → Fin k, ∀ t : Fin k, k.factorial ≤ n → 0 < r →
    (1*(2*r+(k-1))*S ≤ 2*1*n+1*S ∧ 2*1*n ≤ 1*(2*r+(k-1))*S+1*S) →
    (∀ p : ℕ, ∀ i : Fin k, (r+i.val).factorization p ≤ (r+(J p).val).factorization p) →
    (∀ p : ℕ, ∀ i : Fin k, f i.val < f (J p).val → (r+i.val).factorization p < (r+(J p).val).factorization p) →
    (let A := k.primesBelow.image J
     let pay := fun i : Fin k => ∏ p ∈ k.primesBelow with J p = i,
       p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p
     t ∈ A ∧ ∀ j ∈ A, pay j ≤ pay t) →
    5 ≤ t.val → t.val < 11 →
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i ∧ (a i ∣ i.val.factorial * (k-1-i.val).factorial ∨
        (a i ∣ Nat.lcm (Nat.gcd (k-1).factorial (k.factorial / (Icc 1 (k/2)).lcm id))
          (i.val.factorial * (k-1-i.val).factorial) ∧
        ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
          (r+i.val).factorization p ≤ (r+j.val).factorization p) ∨
        (50 ≤ k ∧ a i ∣ Nat.gcd (k-1).factorial (∏ j ∈ univ.erase i, (r+j.val))))) ∧
      (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
        (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) ∧
      (∑ i, a i) ≤ (k-1).factorial ∧
      (∑ i, a i)*r + (∑ i, a i*i.val) = n

def H3 : Prop :=
  let k : ℕ := 21
  let S : ℕ := 34359738368
  let f := fun x : ℕ => (2*x-(k-1))+((k-1)-2*x)
  ∀ n r : ℕ, ∀ J : ℕ → Fin k, ∀ t : Fin k, k.factorial ≤ n → 0 < r →
    (1*(2*r+(k-1))*S ≤ 2*1*n+1*S ∧ 2*1*n ≤ 1*(2*r+(k-1))*S+1*S) →
    (∀ p : ℕ, ∀ i : Fin k, (r+i.val).factorization p ≤ (r+(J p).val).factorization p) →
    (∀ p : ℕ, ∀ i : Fin k, f i.val < f (J p).val → (r+i.val).factorization p < (r+(J p).val).factorization p) →
    (let A := k.primesBelow.image J
     let pay := fun i : Fin k => ∏ p ∈ k.primesBelow with J p = i,
       p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p
     t ∈ A ∧ ∀ j ∈ A, pay j ≤ pay t) →
    11 ≤ t.val → t.val < 17 →
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i ∧ (a i ∣ i.val.factorial * (k-1-i.val).factorial ∨
        (a i ∣ Nat.lcm (Nat.gcd (k-1).factorial (k.factorial / (Icc 1 (k/2)).lcm id))
          (i.val.factorial * (k-1-i.val).factorial) ∧
        ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
          (r+i.val).factorization p ≤ (r+j.val).factorization p) ∨
        (50 ≤ k ∧ a i ∣ Nat.gcd (k-1).factorial (∏ j ∈ univ.erase i, (r+j.val))))) ∧
      (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
        (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) ∧
      (∑ i, a i) ≤ (k-1).factorial ∧
      (∑ i, a i)*r + (∑ i, a i*i.val) = n

def H4 : Prop :=
  let k : ℕ := 21
  let S : ℕ := 34359738368
  let f := fun x : ℕ => (2*x-(k-1))+((k-1)-2*x)
  ∀ n r : ℕ, ∀ J : ℕ → Fin k, ∀ t : Fin k, k.factorial ≤ n → 0 < r →
    (1*(2*r+(k-1))*S ≤ 2*1*n+1*S ∧ 2*1*n ≤ 1*(2*r+(k-1))*S+1*S) →
    (∀ p : ℕ, ∀ i : Fin k, (r+i.val).factorization p ≤ (r+(J p).val).factorization p) →
    (∀ p : ℕ, ∀ i : Fin k, f i.val < f (J p).val → (r+i.val).factorization p < (r+(J p).val).factorization p) →
    (let A := k.primesBelow.image J
     let pay := fun i : Fin k => ∏ p ∈ k.primesBelow with J p = i,
       p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p
     t ∈ A ∧ ∀ j ∈ A, pay j ≤ pay t) →
    17 ≤ t.val → t.val < 21 →
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i ∧ (a i ∣ i.val.factorial * (k-1-i.val).factorial ∨
        (a i ∣ Nat.lcm (Nat.gcd (k-1).factorial (k.factorial / (Icc 1 (k/2)).lcm id))
          (i.val.factorial * (k-1-i.val).factorial) ∧
        ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
          (r+i.val).factorization p ≤ (r+j.val).factorization p) ∨
        (50 ≤ k ∧ a i ∣ Nat.gcd (k-1).factorial (∏ j ∈ univ.erase i, (r+j.val))))) ∧
      (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
        (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) ∧
      (∑ i, a i) ≤ (k-1).factorial ∧
      (∑ i, a i)*r + (∑ i, a i*i.val) = n

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n hn
  obtain ⟨r,hr,cp⟩ := begin_at (k:=21) (S:=34359738368) (by decide) hn (by decide) (by decide)
  obtain ⟨J,hm,hp⟩ := prefer (k:=21) r (fun x => (2*x-(21-1))+((21-1)-2*x)) (by decide)
  let A := (21:ℕ).primesBelow.image J
  let pay := fun i : Fin 21 => ∏ p ∈ (21:ℕ).primesBelow with J p = i,
    p ^ (i.val.factorial * (21-1-i.val).factorial).factorization p
  have yes : A.Nonempty := ⟨J 2,mem_image_of_mem J
    (Nat.mem_primesBelow.mpr ⟨by decide,Nat.prime_two⟩)⟩
  obtain ⟨t,ht,top⟩ := exists_max_image A pay yes
  by_cases e1 : t.val < 5
  · exact h1 n r J t hn hr cp hm hp ⟨ht,top⟩ (by omega) (by omega)
  by_cases e2 : t.val < 11
  · exact h2 n r J t hn hr cp hm hp ⟨ht,top⟩ (by omega) (by omega)
  by_cases e3 : t.val < 17
  · exact h3 n r J t hn hr cp hm hp ⟨ht,top⟩ (by omega) (by omega)
  exact h4 n r J t hn hr cp hm hp ⟨ht,top⟩ (by omega) (by omega)

end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H3_R1

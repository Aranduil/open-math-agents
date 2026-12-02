import OMAStatements.S_oeis_a046232

-- Credit: @Aranduil
-- The digit-family and nth-enumeration techniques follow the merged companion
-- reduction oeis-a263613.R1. The aligned branch is also identified in PR #182428.
namespace OMA.R_oeis_a046232_R1
open OMA.S_oeis_a046232 PowerSeries

/-- Classify a palindromic root whose palindromic cube has the same length as the
    raw cubic convolution. -/
def H1 : Prop := ∀ r : ℕ, 4 ≤ r →
  (Nat.digits 4 r).reverse = Nat.digits 4 r →
  (Nat.digits 4 (r^3)).reverse = Nat.digits 4 (r^3) →
  (Nat.digits 4 (r^3)).length + 2 = 3*(Nat.digits 4 r).length →
  ∃ k : ℕ, r = 4^(k+1)+1

/-- A palindromic cube with a multidigit root has a palindromic root. -/
def H2 : Prop := ∀ r : ℕ, 4 ≤ r →
  (Nat.digits 4 (r^3)).reverse = Nat.digits 4 (r^3) →
  (Nat.digits 4 r).reverse = Nat.digits 4 r

/-- A palindromic multidigit root with a palindromic cube cannot overflow
    its raw cubic convolution into one or two new leading digits. -/
def H3 : Prop := ∀ r : ℕ, 4 ≤ r →
  (Nat.digits 4 r).reverse = Nat.digits 4 r →
  (Nat.digits 4 (r^3)).reverse = Nat.digits 4 (r^3) →
  (Nat.digits 4 (r^3)).length + 2 = 3*(Nat.digits 4 r).length

lemma family (k : ℕ) : P ((4^(k+1)+1)^3) := by
  let z := List.replicate k 0
  let L : List ℕ := [1] ++ z ++ [3] ++ z ++ [3] ++ z ++ [1]
  have value : Nat.ofDigits 4 L = (4^(k+1)+1)^3 := by
    simp [L,z,Nat.ofDigits_append,Nat.ofDigits_cons,Nat.ofDigits_replicate_zero,pow_succ]
    ring
  have digits : Nat.digits 4 ((4^(k+1)+1)^3) = L := by
    rw [← value]
    apply Nat.digits_ofDigits _ (by decide)
    · intro d hd
      simp [L,z,List.mem_replicate] at hd
      omega
    · intro _
      simp [L,List.append_assoc]
  refine ⟨⟨_,rfl⟩,?_⟩
  rw [digits]
  simp [L,z,List.reverse_append,List.append_assoc]

private lemma terms (short : H1) (root : H2) (lengths : H3) :
    a 1 = 0 ∧ a 2 = 1 ∧ ∀ k : ℕ, a (k+3) = (4^(k+1)+1)^3 := by
  let g : ℕ → ℕ | 0 => 0 | 1 => 1 | k+2 => (4^(k+1)+1)^3
  have strict : StrictMono g := by
    apply strictMono_nat_of_lt_succ
    rintro (_|(_|k))
    · decide
    · decide
    · change (4^(k+1)+1)^3 < (4^(k+2)+1)^3
      gcongr <;> omega
  have ran : Set.range g = Set.ofPred P := by
    ext m
    change (∃ n, g n = m) ↔ P m
    constructor
    · rintro ⟨(_|(_|k)),rfl⟩
      · exact ⟨⟨0,rfl⟩,rfl⟩
      · exact ⟨⟨1,rfl⟩,rfl⟩
      · exact family k
    · rintro ⟨⟨r,rfl⟩,pc⟩
      by_cases hr : 4 ≤ r
      · have pr := root r hr pc
        obtain ⟨k,rfl⟩ := short r hr pr pc (lengths r hr pr pc)
        exact ⟨k+2,rfl⟩
      · interval_cases r
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
        · exact (show (Nat.digits 4 (2^3)).reverse ≠ Nat.digits 4 (2^3) by decide) pc |>.elim
        · exact (show (Nat.digits 4 (3^3)).reverse ≠ Nat.digits 4 (3^3) by decide) pc |>.elim
  have inf : (Set.ofPred P).Infinite := ran ▸ Set.infinite_range_of_injective strict.injective
  have nth : Nat.nth P = g := ((Nat.nth_strictMono inf).range_inj strict).mp
    ((Nat.range_nth_of_infinite inf).trans ran.symm)
  simp only [a,nth]
  exact ⟨rfl,rfl,fun _ => rfl⟩

private lemma recurrence (terms : ∀ k : ℕ, a (k+3) = (4^(k+1)+1)^3) (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = 85*(a (n-1) : ℤ)-1428*(a (n-2) : ℤ)+
      5440*(a (n-3) : ℤ)-4096*(a (n-4) : ℤ) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+7 := ⟨n-7,by omega⟩
  rw [show k+7=(k+4)+3 by omega, terms,
      show k+4+3-1=(k+3)+3 by omega, terms,
      show k+4+3-2=(k+2)+3 by omega, terms,
      show k+4+3-3=(k+1)+3 by omega, terms,
      show k+4+3-4=k+3 by omega, terms]
  push_cast
  simp only [pow_add]
  ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a046232.main := by
  intro h₁ h₂ h₃
  obtain ⟨first,second,all⟩ := terms h₁ h₂ h₃
  constructor
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
    rw [show k+1+2=k+3 by omega,all]
    change (4^(k+1)+1)^3 = (4^3)^(k+1)+3*(4^2)^(k+1)+3*4^(k+1)+1
    rw [show (4^3 : ℕ)^(k+1)=(4^(k+1))^3 by rw [←pow_mul,←pow_mul,Nat.mul_comm],
        show (4^2 : ℕ)^(k+1)=(4^(k+1))^2 by rw [←pow_mul,←pow_mul,Nat.mul_comm]]
    ring
  · let S := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ))
    change S*((1-X)*(1-4*X)*(1-16*X)*(1-64*X)) = _
    rw [show S*((1-X)*(1-4*X)*(1-16*X)*(1-64*X)) =
      C (4096 : ℤ)*(X^4*S)-C 5440*(X^3*S)+C 1428*(X^2*S)-C 85*(X^1*S)+S by
        simp only [map_ofNat]; ring,
      show (X : PowerSeries ℤ)^2*(1+40*X-4284*X^2+30080*X^3-28672*X^4) =
        -(C (28672 : ℤ)*X^6)+C 30080*X^5-C 4284*X^4+C 40*X^3+X^2 by
          simp only [map_ofNat]; ring]
    apply PowerSeries.ext
    intro n
    simp only [map_add,map_sub,map_neg,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow,S,coeff_mk]
    by_cases small : n ≤ 6
    · interval_cases n <;> norm_num [first,second,all 0,all 1,all 2,all 3]
    · have step := recurrence all n (by omega)
      simp (disch := omega) only [if_pos,if_neg,mul_zero,neg_zero,add_zero,sub_zero]
      linarith

end OMA.R_oeis_a046232_R1

import OMAReductions.R_mo_462632_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

namespace SmallCongruences

private theorem square9 (x : ℤ) : x^2 % 9 ∈ ([0,1,4,7] : List ℤ) := by
  have h : x^2 % 9 = (x%9)^2 % 9 := by rw [sq, Int.mul_emod x x, sq]
  rw [h]
  have l := Int.emod_nonneg x (by decide : (9:ℤ) ≠ 0)
  have u := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 9)
  generalize x % 9 = y at *
  interval_cases y <;> decide

private theorem param9 (p n : ℤ) (hp : p % 3 = 1) :
    p*n^2 % 9 ∈ ([0,1,4,7] : List ℤ) := by
  rw [Int.mul_emod p]
  have P : p % 9 = 1 ∨ p % 9 = 4 ∨ p % 9 = 7 := by omega
  have N := square9 n
  simp only [List.mem_cons,List.not_mem_nil,or_false] at N
  rcases P with h|h|h <;> rw [h] <;> rcases N with f|f|f|f <;> rw [f] <;> decide

private theorem scalar9 (a x : ℤ) :
    a*x^2 % 9 ∈ ([0,a%9,(4*a)%9,(7*a)%9] : List ℤ) := by
  have h := square9 x
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rw [Int.mul_emod a]
  rcases h with h|h|h|h <;> rw [h]
  · simp
  · simp
  · right; right; left
    rw [mul_comm 4, Int.mul_emod a 4]; rfl
  · right; right; right
    rw [mul_comm 7, Int.mul_emod a 7]; rfl

set_option maxHeartbeats 4000000 in
private theorem table9 :
    ∀ a ∈ ([1,2,3,6,-1,-2,-3,-6] : List ℤ),
    ∀ b ∈ ([1,2,3,6,-1,-2,-3,-6] : List ℤ),
    ∀ c ∈ ([1,2,3,6] : List ℤ),
    a*b*c ∈ ([1,4,9,36] : List ℤ) →
    ∀ r ∈ ([0,1,4,7] : List ℤ),
    ∀ x ∈ ([0,b%9,(4*b)%9,(7*b)%9] : List ℤ),
    (r % 3 ≠ 0 ∨ x % 3 ≠ 0) →
    (x-9*r)%9 ∈ ([0,a%9,(4*a)%9,(7*a)%9] : List ℤ) →
    (x+3*r)%9 ∈ ([0,c%9,(4*c)%9,(7*c)%9] : List ℤ) →
    (a,b,c) ∈ ([(1,1,1),(1,3,3),(2,6,3),(3,1,3),(6,2,3),(6,6,1),(-1,-3,3),(-2,-2,1),(-2,-6,3),(-3,-1,3),(-3,-3,1),(-6,-2,3)] : List (ℤ × ℤ × ℤ)) := by
  decide +kernel

private theorem square16 (x : ℤ) : x^2 % 16 ∈ ([0,1,4,9] : List ℤ) := by
  have h : x^2 % 16 = (x%16)^2 % 16 := by rw [sq, Int.mul_emod x x, sq]
  rw [h]
  have l := Int.emod_nonneg x (by decide : (16:ℤ) ≠ 0)
  have u := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 16)
  generalize x % 16 = y at *
  interval_cases y <;> decide

private theorem param16 (p n : ℤ) (hp : p % 2 = 1) (i : ℤ) (hi : i = p%8) :
    p*n^2 % 16 ∈ ([0,(4*i)%16,i,i+8] : List ℤ) := by
  rw [Int.mul_emod p]
  have N := square16 n
  simp only [List.mem_cons,List.not_mem_nil,or_false] at N ⊢
  rcases N with f|f|f|f <;> rw [f] <;> omega

private theorem scalar16 (a x : ℤ) :
    a*x^2 % 16 ∈ ([0,a%16,(4*a)%16,(9*a)%16] : List ℤ) := by
  have h := square16 x
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rw [Int.mul_emod a]
  rcases h with h|h|h|h <;> rw [h]
  · simp
  · simp
  · right; right; left
    rw [mul_comm 4, Int.mul_emod a 4]; rfl
  · right; right; right
    rw [mul_comm 9, Int.mul_emod a 9]; rfl

set_option maxHeartbeats 4000000 in
private theorem table16 :
    ∀ z ∈ ([(1,1,1),(1,3,3),(2,6,3),(3,1,3),(6,2,3),(6,6,1),(-1,-3,3),(-2,-2,1),(-2,-6,3),(-3,-1,3),(-3,-3,1),(-6,-2,3)] : List (ℤ × ℤ × ℤ)),
    let a := z.1
    let b := z.2.1
    let c := z.2.2
    ∀ i ∈ ([1,3,5,7] : List ℤ),
    ∀ r ∈ ([0,(4*i)%16,i,i+8] : List ℤ),
    ∀ x ∈ ([0,b%16,(4*b)%16,(9*b)%16] : List ℤ),
    (r % 2 ≠ 0 ∨ x % 2 ≠ 0) →
    (x-9*r)%16 ∈ ([0,a%16,(4*a)%16,(9*a)%16] : List ℤ) →
    (x+3*r)%16 ∈ ([0,c%16,(4*c)%16,(9*c)%16] : List ℤ) →
    (a,b,c) ∈ (if i = 1 then ([(1,1,1),(-1,-3,3),(3,1,3),(-3,-3,1)] : List (ℤ × ℤ × ℤ))
      else if i = 5 then [(1,1,1),(-1,-3,3)] else [(1,1,1),(-3,-3,1)]) := by
  decide +kernel

theorem test : OMA.R_mo_462632_R1_H1_R1.H2 := by
  rintro p hp a b c ⟨ha,hb,hc,habc⟩ loc
  have h9 : (a,b,c) ∈ ([(1,1,1),(1,3,3),(2,6,3),(3,1,3),(6,2,3),(6,6,1),(-1,-3,3),(-2,-2,1),(-2,-6,3),(-3,-1,3),(-3,-3,1),(-6,-2,3)] : List (ℤ × ℤ × ℤ)) := by
    obtain ⟨s,t,w,n,h,e,f⟩ := loc 3 (Or.inr rfl) 2
    apply table9 a (by simpa using ha) b (by simpa using hb) c (by simpa using hc)
      (by simpa using habc) _ (param9 p n (by omega)) _ (scalar9 b t)
    · rcases h with ho|ho
      · left
        have h : ((p:ℤ)*n^2)%3 = 1 := by
          rcases show n%3 = 1 ∨ n%3 = 2 by omega with h|h <;>
            rw [sq,Int.mul_emod,Int.mul_emod n n,h,show (p:ℤ)%3 = 1 by omega] <;> decide
        omega
      · right; omega
    · have ee : (b*t^2%9-9*((p:ℤ)*n^2%9))%9 = a*s^2%9 := by
        change (b*t^2-a*s^2)%9 = (9*(p:ℤ)*n^2)%9 at e
        rw [mul_assoc] at e
        omega
      rw [ee]
      exact scalar9 a s
    · have ff : (b*t^2%9+3*((p:ℤ)*n^2%9))%9 = c*w^2%9 := by
        change (c*w^2-b*t^2)%9 = (3*(p:ℤ)*n^2)%9 at f
        rw [mul_assoc] at f
        omega
      rw [ff]
      exact scalar9 c w
  obtain ⟨s,t,w,n,h,e,f⟩ := loc 2 (Or.inl rfl) 4
  have hi : ((p:ℤ)%8) ∈ ([1,3,5,7] : List ℤ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have goal := table16 (a,b,c) h9 _ hi _ (param16 p n (by omega) _ rfl) _ (scalar16 b t)
  have res : (a,b,c) ∈ (if (p:ℤ)%8 = 1 then
      ([(1,1,1),(-1,-3,3),(3,1,3),(-3,-3,1)] : List (ℤ × ℤ × ℤ))
      else if (p:ℤ)%8 = 5 then [(1,1,1),(-1,-3,3)] else [(1,1,1),(-3,-3,1)]) := by
    apply goal
    · rcases h with ho|ho
      · left
        have h : ((p:ℤ)*n^2)%2 = 1 := by
          rw [sq, Int.mul_emod, Int.mul_emod n n,show n%2 = 1 by omega,show (p:ℤ)%2 = 1 by omega]
          decide
        omega
      · right; omega
    · have ee : (b*t^2%16-9*((p:ℤ)*n^2%16))%16 = a*s^2%16 := by
        change (b*t^2-a*s^2)%16 = (9*(p:ℤ)*n^2)%16 at e
        rw [mul_assoc] at e
        omega
      rw [ee]
      exact scalar16 a s
    · have ff : (b*t^2%16+3*((p:ℤ)*n^2%16))%16 = c*w^2%16 := by
        change (c*w^2-b*t^2)%16 = (3*(p:ℤ)*n^2)%16 at f
        rw [mul_assoc] at f
        omega
      rw [ff]
      exact scalar16 c w
  by_cases j : p%8 = 1
  · rw [if_pos j]
    rw [if_pos (show (p:ℤ)%8 = 1 by omega)] at res
    simpa using res
  rw [if_neg j]
  rw [if_neg (show (p:ℤ)%8 ≠ 1 by omega)] at res
  by_cases k : p%8 = 5
  · rw [if_pos k]
    rw [if_pos (show (p:ℤ)%8 = 5 by omega)] at res
    simpa using res
  rw [if_neg k]
  rw [if_neg (show (p:ℤ)%8 ≠ 5 by omega)] at res
  simpa using res

end SmallCongruences

theorem OMA.solution : OMA.R_mo_462632_R1_H1_R1.H2 := SmallCongruences.test

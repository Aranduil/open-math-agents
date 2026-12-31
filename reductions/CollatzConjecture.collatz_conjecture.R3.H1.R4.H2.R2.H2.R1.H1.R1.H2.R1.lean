import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1_H1_R1

-- Credit: @TheBeems
/-! Exact finite adaptive seed-basin witness transport, from every hypothetical
noncut bad start to a moderate prefix of length at most 7 times its bitlength.
Separate the remaining small-seed and sparse-large-seed density obligations.
No arbitrary cutoff on starting size or claim of the full conjecture. -/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1_H1_R1_H2_R1
open Classical

def H1 : Prop :=
  let bits := fun (n L : ℕ) => n ≤ 2^L ∧ (L = 0 ∨ 2^(L-1) < n)
  let word := fun (m k : ℕ) (x e : ℕ→ℕ) => x 0 = m ∧ ∀ i < k, x (i+1)%2 = 1 ∧ 3*x i+1 = 2^(e i)*x (i+1)
  let seed := fun m : ℕ => m ≤ 2^4095 ∨
    ∃ (L k c : ℕ) (x e : ℕ→ℕ), bits m L ∧ k ≤ L ∧
      L+c/2+1 ≤ L-L/2048+3+k/30 ∧ 5*(k/3)+3+3*(c/2+1) ≤ L-L/2048+10 ∧
      word m k x e ∧ (∑ i ∈ Finset.range k,e i) ≤ c+5*k/3
  let cut := fun m : ℕ => seed m ∨ ∃ (k : ℕ) (x e : ℕ→ℕ), 0 < k ∧ word m k x e ∧
    ((seed (x k) ∧ 10*k/3 ≤ ∑ i ∈ Finset.range k,e i) ∨
     ∃ A B : ℕ, bits (x k) A ∧ bits (A+1) B ∧ 10*k/3+4*B ≤ ∑ i ∈ Finset.range k,e i)
  let bad := fun m : ℕ => 13 ≤ m ∧ (m%6 = 1 ∨ m%6 = 3) ∧ ¬ ∃ s : ℕ, CollatzConjecture.collatzStep^[s] m = 1
  let basin := fun (P : ℕ→Prop) (m : ℕ) => bad m ∧ ¬cut m ∧
    ∃ (L k : ℕ) (x e : ℕ→ℕ), bits m L ∧ 0 < k ∧ k ≤ 7*L ∧
      word m k x e ∧ seed (x k) ∧ x k ≤ m ∧ P (x k) ∧ (∑ i ∈ Finset.range k,e i) < 10*k/3
  ∀ d B : ℕ, d ≤ 300 → 0 < d → ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    (2*(d:ℚ))*(∑ m ∈ (Finset.range (3^k)).filter (basin (fun y => y ≤ 2^4095)),(1:ℚ)/m)+(B:ℚ) ≤ (k:ℚ)

def H2 : Prop :=
  let bits := fun (n L : ℕ) => n ≤ 2^L ∧ (L = 0 ∨ 2^(L-1) < n)
  let word := fun (m k : ℕ) (x e : ℕ→ℕ) => x 0 = m ∧ ∀ i < k, x (i+1)%2 = 1 ∧ 3*x i+1 = 2^(e i)*x (i+1)
  let seed := fun m : ℕ => m ≤ 2^4095 ∨
    ∃ (L k c : ℕ) (x e : ℕ→ℕ), bits m L ∧ k ≤ L ∧
      L+c/2+1 ≤ L-L/2048+3+k/30 ∧ 5*(k/3)+3+3*(c/2+1) ≤ L-L/2048+10 ∧
      word m k x e ∧ (∑ i ∈ Finset.range k,e i) ≤ c+5*k/3
  let cut := fun m : ℕ => seed m ∨ ∃ (k : ℕ) (x e : ℕ→ℕ), 0 < k ∧ word m k x e ∧
    ((seed (x k) ∧ 10*k/3 ≤ ∑ i ∈ Finset.range k,e i) ∨
     ∃ A B : ℕ, bits (x k) A ∧ bits (A+1) B ∧ 10*k/3+4*B ≤ ∑ i ∈ Finset.range k,e i)
  let bad := fun m : ℕ => 13 ≤ m ∧ (m%6 = 1 ∨ m%6 = 3) ∧ ¬ ∃ s : ℕ, CollatzConjecture.collatzStep^[s] m = 1
  let basin := fun (P : ℕ→Prop) (m : ℕ) => bad m ∧ ¬cut m ∧
    ∃ (L k : ℕ) (x e : ℕ→ℕ), bits m L ∧ 0 < k ∧ k ≤ 7*L ∧
      word m k x e ∧ seed (x k) ∧ x k ≤ m ∧ P (x k) ∧ (∑ i ∈ Finset.range k,e i) < 10*k/3
  ∀ d M B : ℕ, d ≤ 300 → 0 < d → ∃ k : ℕ, M ≤ k ∧
    (2*(d:ℚ))*(∑ m ∈ (Finset.range (3^k)).filter (basin (fun y => 2^4095 < y)),(1:ℚ)/m)+(B:ℚ) ≤ (k:ℚ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2
  let bits := fun (n L : ℕ) => n ≤ 2^L ∧ (L = 0 ∨ 2^(L-1) < n)
  let word := fun (m k : ℕ) (x e : ℕ→ℕ) => x 0 = m ∧ ∀ i < k, x (i+1)%2 = 1 ∧ 3*x i+1 = 2^(e i)*x (i+1)
  let seed := fun m : ℕ => m ≤ 2^4095 ∨
    ∃ (L k c : ℕ) (x e : ℕ→ℕ), bits m L ∧ k ≤ L ∧
      L+c/2+1 ≤ L-L/2048+3+k/30 ∧ 5*(k/3)+3+3*(c/2+1) ≤ L-L/2048+10 ∧
      word m k x e ∧ (∑ i ∈ Finset.range k,e i) ≤ c+5*k/3
  let cut := fun m : ℕ => seed m ∨ ∃ (k : ℕ) (x e : ℕ→ℕ), 0 < k ∧ word m k x e ∧
    ((seed (x k) ∧ 10*k/3 ≤ ∑ i ∈ Finset.range k,e i) ∨
     ∃ A B : ℕ, bits (x k) A ∧ bits (A+1) B ∧ 10*k/3+4*B ≤ ∑ i ∈ Finset.range k,e i)
  let bad := fun m : ℕ => 13 ≤ m ∧ (m%6 = 1 ∨ m%6 = 3) ∧ ¬ ∃ s : ℕ, CollatzConjecture.collatzStep^[s] m = 1
  let basin := fun (P : ℕ→Prop) (m : ℕ) => bad m ∧ ¬cut m ∧
    ∃ (L k : ℕ) (x e : ℕ→ℕ), bits m L ∧ 0 < k ∧ k ≤ 7*L ∧
      word m k x e ∧ seed (x k) ∧ x k ≤ m ∧ P (x k) ∧ (∑ i ∈ Finset.range k,e i) < 10*k/3
  let collatzStep := fun n : ℕ => if n%2 = 0 then n/2 else 3*n+1

  have odd_factor (n : ℕ) (hn : 0 < n) : ∃ a y : ℕ, y%2 = 1 ∧ n = 2^a*y := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases he : n%2 = 0
      · obtain ⟨a,y,hy,hfact⟩ := ih (n/2) (by omega) (by omega)
        refine ⟨a+1,y,hy,?_⟩
        rw [pow_succ, Nat.mul_right_comm, ← hfact]
        omega
      · exact ⟨0,n,by omega,by simp⟩

  have iterate_doubling (a y : ℕ) : collatzStep^[a] (2^a*y) = y := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Function.iterate_succ_apply, pow_succ]
      have he : (2^a*2*y)%2 = 0 := Nat.mod_eq_zero_of_dvd ⟨2^a*y,by ring⟩
      rw [show collatzStep (2^a*2*y)  =  2^a*y by
        dsimp only [collatzStep]; rw [if_pos he]
        rw [show 2^a*2*y = (2^a*y)*2 by ring]
        simp]
      exact ih

  have odd_edge_iterate {x y a : ℕ} (hx : x%2 = 1) (he : 3*x+1 = 2^a*y) :
      collatzStep^[a+1] x = y := by
    rw [Function.iterate_succ_apply,show collatzStep x = 3*x+1 by
      simp [collatzStep,hx],he]
    exact iterate_doubling _ _

  let BadOdd := fun m : ℕ => 100 ≤ m ∧ m%2 = 1 ∧ ¬ ∃ s, collatzStep^[s] m = 1

  have small_odd_hits (x : ℕ) (hx : x < 100) (ho : x%2 = 1) : ∃ s, collatzStep^[s] x = 1 := by
    let eval : ℕ→ℕ→ℕ := Nat.rec id (fun _ f n => f (if n=1 then 1 else collatzStep n))
    have fh (k n : ℕ) (h : eval k n=1) : ∃ s, collatzStep^[s] n=1 := by
      induction k generalizing n with
      | zero => exact ⟨0,h⟩
      | succ k ih =>
        by_cases hn : n=1
        · exact ⟨0,hn⟩
        obtain ⟨s,hs⟩ := ih (collatzStep n) (by simpa [eval,hn] using h)
        exact ⟨s+1,by simpa only [Function.iterate_succ_apply] using hs⟩
    have htable : (List.range 100).all (fun n => (n % 2 == 0) || (eval 128 n == 1)) = true := by
      dsimp only [eval,collatzStep]
      decide
    have h := List.all_eq_true.mp htable x (List.mem_range.mpr hx)
    simp only [Bool.or_eq_true,beq_iff_eq] at h
    exact fh 128 x (h.resolve_left (by omega))

  have bad_step {x y a : ℕ} (hx : BadOdd x) (hy : y%2 = 1)
      (he : 3*x+1 = 2^a*y) : BadOdd y := by
    have hreach := odd_edge_iterate hx.2.1 he
    have hn : ¬ ∃ s, collatzStep^[s] y = 1 := by
      rintro ⟨s,hs⟩
      exact hx.2.2 ⟨s+(a+1),by rw [Function.iterate_add_apply,hreach,hs]⟩
    exact ⟨by_contra (fun h => hn (small_odd_hits y (by omega) hy)),hy,hn⟩

  let factorOdd : ℕ → ℕ×ℕ := fun x : ℕ =>
    let h := odd_factor (3*x+1) (by omega)
    (h.choose,h.choose_spec.choose)

  have factorOdd_spec (x : ℕ) : (factorOdd x).2%2 = 1 ∧ 3*x+1 = 2^(factorOdd x).1*(factorOdd x).2 := by
    dsimp only [factorOdd]
    exact (odd_factor (3*x+1) (by omega)).choose_spec.choose_spec

  let accNext := fun x : ℕ => (factorOdd x).2
  let accExp := fun x : ℕ => (factorOdd x).1

  have accNext_bad {x : ℕ} (hx : BadOdd x) : BadOdd (accNext x) :=
    bad_step hx (factorOdd_spec x).1 (factorOdd_spec x).2

  have accIter_bad {m : ℕ} (hm : BadOdd m) (i : ℕ) : BadOdd (accNext^[i] m) := by
    induction i with
    | zero => simpa using hm
    | succ i ih => rw [Function.iterate_succ_apply']; exact accNext_bad ih

  have accIter_word (m k : ℕ) :
      word m k (fun i => accNext^[i] m) (fun i => accExp (accNext^[i] m)) := by
    refine ⟨rfl,?_⟩
    intro i hi
    dsimp only
    rw [Function.iterate_succ_apply']
    exact factorOdd_spec _

  have all_bits (m : ℕ) : ∃ L, bits m L := by
    have hpow : ∀ n : ℕ, n ≤ 2^n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        have hp : 0 < (2:ℕ)^n := by positivity
        omega
    let h : ∃ L : ℕ, m ≤ 2^L := ⟨m,hpow m⟩
    refine ⟨Nat.find h,Nat.find_spec h,?_⟩
    by_cases hz : Nat.find h = 0
    · exact Or.inl hz
    · exact Or.inr (by
        by_contra hn
        have hh : m ≤ 2^(Nat.find h-1) := by omega
        have := Nat.find_min' h hh
        omega)

  let total (k : ℕ) (e : ℕ→ℕ) : ℕ := ∑ i ∈ Finset.range k, e i

  let budget (L k c : ℕ) : Prop :=
    k≤L ∧ L+c/2+1≤L-L/2048+3+k/30 ∧
    5*(k/3)+3+3*(c/2+1)≤L-L/2048+10

  let seedDepth (n : ℕ) : Prop := n≤2^4095 ∨
    ∃ (L k c : ℕ) (x e : ℕ→ℕ),
      bits n L ∧ budget L k c ∧ word n k x e ∧ total k e≤c+5*k/3

  have bits_le (x L : ℕ) (hx : bits x L) (B : ℕ) (h : x≤2^B) :
      L≤B := by
    by_contra! hlt
    have hlo := hx.2.resolve_left (by omega)
    have hb : (2:ℕ)^B ≤ 2^(L-1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

  have bits_exists (n : ℕ) : ∃ L, bits n L := by
    have hpow (x : ℕ) : x≤2^x := by
      induction x with
      | zero => simp
      | succ x ih =>
        rw [pow_succ]
        have hp : 0<(2:ℕ)^x := by positivity
        omega
    let p : ℕ → Prop := fun L => n≤2^L
    have hn : ∃ L, p L := ⟨n,hpow n⟩
    refine ⟨Nat.find hn,Nat.find_spec hn,?_⟩
    by_cases hz : Nat.find hn=0
    · exact Or.inl hz
    · refine Or.inr ?_
      by_contra! hh
      have hlt : Nat.find hn-1<Nat.find hn := by omega
      exact Nat.find_min hn hlt hh

  have automatic_seed_to_6143 {n : ℕ} (hn : n≤2^6143) : seedDepth n := by
    obtain ⟨L,hL⟩ := bits_exists n
    have h : L≤6143 := bits_le n L hL 6143 hn
    refine Or.inr ⟨L,0,0,fun _=>n,fun _=>0,hL,?_,?_,?_⟩
    · unfold budget
      omega
    · unfold word
      simp
    · simp [total]

  /-  The exact two seed budgets leave substantial slack in the total
  valuation at the half-bitlength window. This does not follow from
  the zero-slack 5/3 argument. -/
  have half_test_positive_budget (L : ℕ) (hL : 6144≤L) :
      let k := L/2
      let c := 2*(k/30+2-L/2048)
      budget L k c ∧ 173*k≤100*(c+5*k/3+1) := by
    dsimp [budget]
    omega

  /-  Natural-number affine product with a higher floor used only while the
  orbit has not already produced a small seed. -/
  have actual_floor_thousand_product {m k : ℕ} {x e : ℕ→ℕ}
      (hw : word m k x e) (hf : ∀ i<k, 1000≤x i) :
      (1000:ℕ)^k * 2^(total k e) * x k ≤ 3001^k * x 0 := by
    induction k with
    | zero => simp [total]
    | succ k ih =>
      have hprev : word m k x e := ⟨hw.1,fun i hi=>hw.2 i (by omega)⟩
      have h := ih hprev (fun i hi=>hf i (by omega))
      have hs := (hw.2 k (by omega)).2
      have hfloor := hf k (by omega)
      have hh : 1000*(2^(e k)*x (k+1)) ≤ 3001*x k := by rw [←hs]; omega
      have hsum : total (k+1) e=total k e+e k := by
        simp [total,Finset.sum_range_succ]
      calc
        1000^(k+1)*2^(total (k+1) e)*x (k+1)
            = (1000^k*2^(total k e))*(1000*(2^(e k)*x (k+1))) := by
               rw [hsum,pow_add,pow_succ (1000:ℕ)]; ring
        _ ≤ (1000^k*2^(total k e))*(3001*x k) := Nat.mul_le_mul_left _ hh
        _ = 3001*(1000^k*2^(total k e)*x k) := by ring
        _ ≤ 3001*(3001^k*x 0) := Nat.mul_le_mul_left _ h
        _ = 3001^(k+1)*x 0 := by rw [pow_succ]; ring

  have thousand_certificate :
      (3001:ℕ)^700≤1000^700*2^1110 := by
    have h0 : (3001:ℕ)^70≤1000^70*2^111 := by decide
    have h := Nat.pow_le_pow_left h0 10
    simpa only [mul_pow,←pow_mul] using h

  /-  The actual +1 is retained. Each complete 7 units of length,
  rounded upward, are paid by one bit of drop. -/
  have half_test_seven_drop {m k : ℕ} {x e : ℕ→ℕ}
      (hw : word m k x e) (hf : ∀ i<k, 1000≤x i) (hk : 600≤k)
      (hA : 173*k≤100*total k e) :
      (2:ℕ)^((k+6)/7)*x k≤x 0 := by
    let D := (k+6)/7
    have hE : 700*D+1110*k≤700*total k e := by dsimp [D]; omega
    have H := Nat.pow_le_pow_left (actual_floor_thousand_product hw hf) 700
    simp only [mul_pow,←pow_mul] at H
    rw [Nat.mul_comm k 700, pow_mul (1000:ℕ) 700 k,
      Nat.mul_comm (total k e) 700, pow_mul (3001:ℕ) 700 k] at H
    have hrow := Nat.pow_le_pow_left thousand_certificate k
    rw [mul_pow,←pow_mul (2:ℕ)] at hrow
    have hc :
        (1000^700:ℕ)^k*((2^D*x k)^700) ≤ (1000^700:ℕ)^k*(x 0)^700 := by
      rw [mul_pow,←pow_mul (2:ℕ) D 700,Nat.mul_comm D 700]
      have hp : (2:ℕ)^(700*D)*2^(1110*k)≤2^(700*total k e) := by
        rw [←pow_add]
        exact Nat.pow_le_pow_right (by decide) hE
      have hp' := Nat.mul_le_mul_right (x k^700) (Nat.mul_le_mul_left ((1000^700:ℕ)^k) hp)
      have hr : (2:ℕ)^(1110*k)*((1000^700:ℕ)^k*(2^(700*D)*x k^700))
          ≤ ((1000^700:ℕ)^k*2^(1110*k))*(x 0)^700 := by
        calc
          _ = ((1000^700:ℕ)^k*(2^(700*D)*2^(1110*k)))*x k^700 := by ring
          _ ≤ (((1000^700:ℕ)^k)*2^(700*total k e))* x k^700 := hp'
          _ ≤ ((3001^700:ℕ)^k)*(x 0)^700 := H
          _ ≤ _ := Nat.mul_le_mul_right _ hrow
      have hr' :
          ((1000^700:ℕ)^k*(2^(700*D)*x k^700))*(2:ℕ)^(1110*k)
            ≤ (((1000^700:ℕ)^k)*(x 0)^700)*(2:ℕ)^(1110*k) := by
        simpa only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hr
      exact Nat.le_of_mul_le_mul_right hr' (by positivity)
    have ht := Nat.le_of_mul_le_mul_left hc (by positivity : 0<(1000^700:ℕ)^k)
    by_contra! hn
    exact (not_le_of_gt (Nat.pow_lt_pow_left hn (by decide))) ht

  /-  For an actual infinite odd trajectory, an eligible seed is always
  reachable in at most 7 times the starting upper bit budget. The floor
  1000 is not an added trajectory hypothesis: an earlier smaller site
  is already an eligible seed. -/
  have actual_direct_seed_depth_seven (x e : ℕ→ℕ)
      (hw : ∀ i, x i%2=1 ∧ 3*x i+1=2^(e i)*x (i+1)) :
      ∀ L s, x s≤2^L → ∃ k≤7*L, seedDepth (x (s+k)) ∧ x (s+k)≤x s := by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro s hL
      by_cases hseed : seedDepth (x s)
      · exact ⟨0,by omega,by simpa using hseed,by simp⟩
      obtain ⟨B,hB⟩ := bits_exists (x s)
      have hBL : B≤L := bits_le _ _ hB L hL
      have hLarge : 6144≤B := by
        by_contra! hb
        have hP : (2:ℕ)^B ≤ 2^6143 := Nat.pow_le_pow_right (by decide) (by omega)
        exact hseed (automatic_seed_to_6143 (hB.1.trans hP))
      have hstart : (1000:ℕ)≤x s := by
        have hp : (1000:ℕ)≤2^(B-1) :=
          (by decide : (1000:ℕ)≤2^10).trans (Nat.pow_le_pow_right (by decide) (by omega))
        exact hp.trans (hB.2.resolve_left (by omega)).le
      let k := B/2
      by_cases hsmall : ∃ i<k, x (s+i)<1000
      · obtain ⟨i,hi,hs⟩ := hsmall
        have hcap : x (s+i)≤2^4095 := hs.le.trans
          ((by decide : (1000:ℕ)≤2^10).trans (Nat.pow_le_pow_right (by decide) (by omega)))
        exact ⟨i,by dsimp [k] at hi; omega,Or.inl hcap,hs.le.trans hstart⟩
      have hf : ∀ i<k, 1000≤x (s+i) := by
        intro i hi
        by_contra! h
        exact hsmall ⟨i,hi,h⟩
      let c := 2*(k/30+2-B/2048)
      have hWord : word (x s) k (fun i=>x (s+i)) (fun i=>e (s+i)) :=
        ⟨by simp,fun i _=>by simpa only [Nat.add_assoc] using ⟨(hw (s+i+1)).1,(hw (s+i)).2⟩⟩
      obtain ⟨hBudget,hA0⟩ := half_test_positive_budget B hLarge
      change budget B k c at hBudget
      change 173*k≤100*(c+5*k/3+1) at hA0
      have hA : c+5*k/3<total k (fun i=>e (s+i)) := by
        by_contra! hc
        apply hseed
        exact Or.inr ⟨B,k,c,(fun i=>x (s+i)),(fun i=>e (s+i)),hB,hBudget,hWord,hc⟩
      let D := (k+6)/7
      have hdrop : (2:ℕ)^D*x (s+k)≤x s := by
        simpa [D] using half_test_seven_drop hWord hf (by dsimp [k]; omega) (by omega)
      have hD : 0<D := by dsimp [D,k]; omega
      have hPay : k≤7*D := by dsimp [D]; omega
      have hpD : (2:ℕ)^D≤2^L := by
        have hh : 1≤x (s+k) := by have := (hw (s+k)).1; omega
        exact (by simpa using Nat.mul_le_mul_left (2^D) hh : 2^D≤2^D*x (s+k)).trans
          (hdrop.trans hL)
      have hDL : D≤L := by
        by_contra! hn
        exact (not_lt_of_ge hpD) (Nat.pow_lt_pow_right (by decide) hn)
      have ht : x (s+k)≤2^(L-D) := by
        have he : (2:ℕ)^L=2^D*2^(L-D) := by
          rw [←pow_add,show D+(L-D)=L by omega]
        apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(2:ℕ)^D)
        exact (hdrop.trans hL).trans_eq he
      obtain ⟨t,ht',hseed',hsm⟩ := ih (L-D) (by omega) (s+k) ht
      refine ⟨k+t,by omega,by simpa only [Nat.add_assoc] using hseed',?_⟩
      have hpow : 1≤(2:ℕ)^D := by
        have hps : 0<(2:ℕ)^D := by positivity
        omega
      have hl : x (s+k)≤x s :=
        (by simpa using Nat.mul_le_mul_right (x (s+k)) hpow : x (s+k)≤2^D*x (s+k)).trans hdrop
      simpa only [Nat.add_assoc] using hsm.trans hl


  have bad_seed_with_linear_budget (m L : ℕ) (hm : BadOdd m) (hL : m ≤ 2^L) :
      ∃ k, k ≤ 7*L ∧ seed (accNext^[k] m) ∧ BadOdd (accNext^[k] m) ∧
        accNext^[k] m ≤ m := by
    let x := fun i => accNext^[i] m
    let e := fun i => accExp (x i)
    have ht : ∀ i, x i%2=1 ∧ 3*x i+1=2^(e i)*x (i+1) := by
      intro i
      exact ⟨(accIter_bad hm i).2.1, ((accIter_word m (i+1)).2 i (by omega)).2⟩
    have h0 : x 0≤2^L := by simpa [x] using hL
    obtain ⟨k,hk,hs,hsmall⟩ := actual_direct_seed_depth_seven x e ht L 0 h0
    have hf : seed (x (0+k)) := by
      rcases hs with h | ⟨J,K,C,X,E,hb,hbu,hw,hA⟩
      · exact Or.inl h
      · exact Or.inr ⟨J,K,C,X,E,hb,hbu.1,hbu.2.1,hbu.2.2,hw,hA⟩
    exact ⟨k,hk,by simpa only [Nat.zero_add,x] using hf,accIter_bad hm k,by simpa [x] using hsmall⟩

  have moderate_seed_cover (m L : ℕ) (hm : BadOdd m) (hL : bits m L)
      (hc : ¬cut m) : ∃ (k : ℕ) (x e : ℕ→ℕ),
        0 < k ∧ k ≤ 7*L ∧ word m k x e ∧ seed (x k) ∧ BadOdd (x k) ∧ x k ≤ m ∧
        (∑ i ∈ Finset.range k,e i) < 10*k/3 := by
    obtain ⟨k,hk,hs,hb,hmle⟩ := bad_seed_with_linear_budget m L hm hL.1
    let x := fun i => accNext^[i] m
    let e := fun i => accExp (x i)
    have hw : word m k x e := accIter_word m k
    have hkp : 0 < k := by
      by_contra hkn
      have hz : k = 0 := by omega
      subst k
      exact hc (Or.inl (by simpa using hs))
    have hA : (∑ i ∈ Finset.range k,e i) < 10*k/3 := by
      by_contra hn
      exact hc (Or.inr ⟨k,x,e,hkp,hw,Or.inl ⟨hs,by omega⟩⟩)
    exact ⟨k,x,e,hkp,hk,hw,hs,hb,hmle,hA⟩

  have step_eq : collatzStep  =  CollatzConjecture.collatzStep := by
    funext n
    simp [collatzStep,CollatzConjecture.collatzStep,Nat.even_iff]

  have basin_cover (m : ℕ) (hm : bad m) (hc : ¬cut m) :
      basin (fun y => y ≤ 2^4095) m ∨ basin (fun y => 2^4095 < y) m := by
    have ho : m%2 = 1 := by rcases hm.2.1 with h|h <;> omega
    have he : ¬ ∃ s, collatzStep^[s] m = 1 := by simpa [step_eq] using hm.2.2
    have h100 : 100 ≤ m := by
      by_contra h
      exact he (small_odd_hits m (by omega) ho)
    have hb : BadOdd m := ⟨h100,ho,he⟩
    obtain ⟨L,hL⟩ := all_bits m
    obtain ⟨k,x,e,hkp,hkl,hw,hs,hbad,hsmall,hA⟩ := moderate_seed_cover m L hb hL hc
    by_cases hsmall' : x k ≤ 2^4095
    · exact Or.inl ⟨hm,hc,L,k,x,e,hL,hkp,hkl,hw,hs,hsmall,hsmall',hA⟩
    · exact Or.inr ⟨hm,hc,L,k,x,e,hL,hkp,hkl,hw,hs,hsmall,by omega,hA⟩

  intro d M B hd hdp
  obtain ⟨N,hN⟩ := h1 d B hd hdp
  obtain ⟨k,hk,hLarge⟩ := h2 d (max M N) B hd hdp
  have hSmall := hN k (le_trans (le_max_right M N) hk)
  refine ⟨k,le_trans (le_max_left M N) hk,?_⟩
  let V := Finset.range (3^k)
  let S := V.filter (basin (fun y => y ≤ 2^4095))
  let T := V.filter (basin (fun y => 2^4095 < y))
  let U := V.filter (fun m => bad m ∧ ¬cut m)
  have hsub : U⊆S∪T := by
    intro m hm
    obtain ⟨hmV,hb,hc⟩ := Finset.mem_filter.mp hm
    rcases basin_cover m hb hc with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmV,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmV,h⟩)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => (1:ℚ)/m) hsub (by intros; positivity)
  have hsum := Finset.sum_union_inter (s₁:=S) (s₂:=T) (f:=fun m : ℕ => (1:ℚ)/m)
  have h0 : 0 ≤ ∑ m ∈ S∩T, (1:ℚ)/m := Finset.sum_nonneg (by intros; positivity)
  have hbound : (∑ m∈U,(1:ℚ)/m) ≤ (∑ m∈S,(1:ℚ)/m)+(∑ m∈T,(1:ℚ)/m) := by linarith
  have hSmall' : (2*(d:ℚ))*(∑ m∈S,(1:ℚ)/m)+(B:ℚ) ≤ (k:ℚ) := by
    refine le_trans ?_ hSmall
    apply le_of_eq
    apply congrArg (fun q : ℚ => (2*(d:ℚ))*q+(B:ℚ))
    apply Finset.sum_congr
    · ext m
      simp only [S,V,Finset.mem_filter,basin,bad,cut,seed,bits,word] <;> rfl
    · intro m hm
      rfl
  have hLarge' : (2*(d:ℚ))*(∑ m∈T,(1:ℚ)/m)+(B:ℚ) ≤ (k:ℚ) := by
    refine le_trans ?_ hLarge
    apply le_of_eq
    apply congrArg (fun q : ℚ => (2*(d:ℚ))*q+(B:ℚ))
    apply Finset.sum_congr
    · ext m
      simp only [T,V,Finset.mem_filter,basin,bad,cut,seed,bits,word] <;> rfl
    · intro m hm
      rfl
  have hmul := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg d : (0:ℚ) ≤ d)
  have hdone : (d:ℚ)*(∑ m∈U,(1:ℚ)/m)+(B:ℚ) ≤ (k:ℚ) := by
    linarith only [hmul,hSmall',hLarge']
  refine le_trans ?_ hdone
  apply le_of_eq
  apply congrArg (fun q : ℚ => (d:ℚ)*q+(B:ℚ))
  apply Finset.sum_congr
  · ext m
    simp only [U,V,Finset.mem_filter,bad,cut,seed,bits,word] <;> rfl
  · intro m hm
    rfl

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1_H1_R1_H2_R1

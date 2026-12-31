import OMAReductions.R_oeis_a213537_R2_H1_R1_H2_R2

-- Reduction oeis-a213537.R2.H1.R1.H2.R2.H1.R1 of step oeis-a213537.R2.H1.R1.H2.R2.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a213537_R2_H1_R1_H2_R2_H1_R1


open OMA.S_oeis_a213537 Finset

/-!
# A finite return test for the Benstock recurrence
Sources: https://oeis.org/A213537, https://oeis.org/A213536
The previous jump sieve and the telescoping method are from
@PythonProgrammer77, PR #405233, after @sunidhiashtekar and @Zihanbubu.

Start on b(k) = 3(k+6) with k congruent to 177 modulo 2574. Write
E(i) = b(k+i) - 3(k+i). With c = 3 at even offsets and 7 at odd offsets
the jump is gcd(k+i+c, E(i)-3c) as long as E(i)>3c. Keep only the part
of this gcd dividing 45045 = 9*5*7*11*13. Now k modulo 90090 suffices.
The 35 rows below are a certificate, checked by the kernel at every
transition. They all return at odd times at most 49 and within budget.

At the first deviation the true jump x divides f = E(i)-3c and satisfies
gcd(x,45045) = g, the predicted jump. The finite test also checks all
possible such x when f does not divide 45045. There are just 38 triples
(offset, f, x) on the resulting list. This leaves the two earliest
possible departures and the later ones as separate open problems.
-/

private lemma move (j : ℕ) : b (j+1) = b j + d j := by
  have h : b j ≤ b (j+1) := by rw [b]; omega
  unfold d
  omega

private lemma total (k r : ℕ) :
    b (k+r) = b k + r + ∑ i ∈ range r, (d (k+i) - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have pos : 0 < d (k+r) := by
      have h : b (k+r) < b ((k+r)+1) := by
        rw [b]
        apply Nat.lt_add_of_pos_right
        split <;> exact Nat.gcd_pos_of_pos_left _ (by omega)
      exact Nat.sub_pos_of_lt h
    rw [sum_range_succ, ← Nat.add_assoc, move, ih]
    omega

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
private theorem walk (k : ℕ) (hk : k % 2574 = 177) (start : b k = 3*(k+6)) :
    (∃ r : ℕ, r%2 = 1 ∧ r ≤ 49 ∧ 6*r+24 ≤ k ∧ b (k+r) ≤ 3*(k+r)+20) ∨
    (∃ i f : ℕ, (i,f,d (k+i)) ∈ ([
      (4,31,31), (5,17,17), (8,25,25), (8,29,29), (10,29,29),
      (12,17,17), (12,23,23), (13,25,25), (14,19,19), (14,37,37),
      (15,23,23), (16,19,19), (17,19,19), (18,17,17), (18,19,19),
      (18,23,23), (18,29,29), (19,51,17), (20,17,17), (20,19,19),
      (20,25,25), (20,61,61), (21,47,47), (22,29,29), (22,57,19),
      (23,43,43), (24,17,17), (24,53,53), (28,51,17), (29,37,37),
      (30,17,17), (30,47,47), (32,43,43), (33,29,29), (38,31,31),
      (39,17,17), (42,23,23), (44,19,19)] : List (ℕ × ℕ × ℕ)) ∧
      b (k+i) = 3*(k+i+(if i%2=0 then 3 else 7))+f ∧
      (∀ j < i, d (k+j) ∣ 45045) ∧
      (∀ j ≤ i, j%2 = 1 → 3*(k+j)+20 < b (k+j))) := by
  let exceptions : List (ℕ × ℕ × ℕ) := [
      (4,31,31), (5,17,17), (8,25,25), (8,29,29), (10,29,29),
      (12,17,17), (12,23,23), (13,25,25), (14,19,19), (14,37,37),
      (15,23,23), (16,19,19), (17,19,19), (18,17,17), (18,19,19),
      (18,23,23), (18,29,29), (19,51,17), (20,17,17), (20,19,19),
      (20,25,25), (20,61,61), (21,47,47), (22,29,29), (22,57,19),
      (23,43,43), (24,17,17), (24,53,53), (28,51,17), (29,37,37),
      (30,17,17), (30,47,47), (32,43,43), (33,29,29), (38,31,31),
      (39,17,17), (42,23,23), (44,19,19)]
  let times : List ℕ := [15, 23, 15, 21, 27, 15, 23, 15, 21, 15, 23, 23, 15, 25, 15, 15, 23, 23, 21, 15, 15, 23, 15, 21, 21, 33, 27, 15, 25, 15, 15, 23, 49, 21, 15]
  let tab : List (List ℕ) := [[18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 38, 36, 34, 32, 30, 30, 28, 26, 24, 26, 28, 26, 24, 22, 20, 18],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 36, 38, 36, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 34, 44, 42, 46, 44, 42, 40, 38, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 38, 36, 34, 32, 30, 30, 28, 26, 24, 26, 28, 26, 24, 22, 20, 18],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 36, 38, 36, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 28, 32, 30, 28, 26, 24, 22, 20, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 38, 36, 34, 32, 30, 30, 28, 26, 24, 26, 28, 26, 24, 22, 20, 18],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 36, 38, 36, 36, 36, 34, 32, 30, 28, 32, 30, 28, 26, 24, 22, 20, 18],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 38, 36, 34, 32, 30, 30, 28, 26, 24, 26, 28, 26, 24, 22, 20, 18],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 28, 32, 30, 28, 26, 24, 22, 20, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 36, 38, 36, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 38, 36, 34, 32, 30, 30, 28, 26, 24, 26, 28, 26, 24, 22, 20, 18],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 36, 38, 36, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 28, 32, 30, 28, 26, 28, 26, 24, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 34, 44, 42, 46, 44, 42, 40, 38, 36, 34, 36, 38, 36, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 38, 36, 34, 32, 30, 48, 46, 44, 42, 40, 38, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 36, 38, 36, 36, 36, 34, 32, 30, 34, 32, 30, 28, 26, 24, 22, 20, 18],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 38, 36, 34, 32, 30, 30, 28, 26, 24, 26, 28, 26, 24, 22, 20, 18],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 34, 44, 46, 48, 46, 44, 42, 42, 72, 70, 68, 66, 64, 62, 60, 58, 56, 60, 58, 56, 54, 52, 50, 48, 46, 44, 42, 40, 38, 36, 34, 32, 30, 28, 26, 24, 22, 20, 18],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 36, 38, 36, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20],
      [18, 24, 22, 32, 40, 38, 36, 36, 34, 32, 30, 28, 26, 24, 22, 20]]
  have audit : ∀ t : Fin 35,
      let s := 177 + 2574 * t.val
      let r := (times.getD t.val 0)
      let E := fun j : ℕ => (tab.getD t.val []).getD j 0
      r % 2 = 1 ∧ r ≤ 49 ∧ 6*r+24 ≤ s ∧ E 0 = 18 ∧ E r ≤ 20 ∧
      ∀ j : Fin r,
        let c := if j.val % 2 = 0 then 3 else 7
        let f := E j.val - 3*c
        let g := Nat.gcd (s + j.val + c) (Nat.gcd f 45045)
        3*c < E j.val ∧ E (j.val+1)+3 = E j.val + g ∧
          (f ∣ 45045 ∨ ∀ x : Fin (f+1),
            x.val ∣ f → Nat.gcd x.val 45045 = g → x.val ≠ g →
              (j.val, f, x.val) ∈ exceptions) := by
    dsimp only [times, tab, exceptions]
    decide +kernel
  let t : Fin 35 := ⟨(k / 2574) % 35, Nat.mod_lt _ (by decide)⟩
  let s := 177 + 2574 * t.val
  have hs : s = k % 90090 := by
    dsimp [s,t]
    omega
  have hlo : s ≤ k := hs ▸ Nat.mod_le _ _
  have hmod : k ≡ s [MOD 45045] := by
    rw [hs]
    exact (Nat.mod_mod_of_dvd k (show 45045 ∣ 90090 by decide)).symm
  let r := times.getD t.val 0
  let E := fun j : ℕ => (tab.getD t.val []).getD j 0
  obtain ⟨odd,cap,lim,e0,er,trans⟩ := audit t
  change 6*r+24 ≤ s at lim
  change E 0 = 18 at e0
  change E r ≤ 20 at er
  by_cases all : ∀ j : ℕ, j ≤ r → b (k+j) = 3*(k+j)+E j
  · left
    exact ⟨r,odd,cap,by omega,by have := all r le_rfl; omega⟩
  right
  have broken : ∃ i : ℕ, i < r ∧ (∀ j ≤ i, b (k+j) = 3*(k+j)+E j) ∧
      b (k+(i+1)) ≠ 3*(k+(i+1))+E (i+1) := by
    by_contra! no
    apply all
    intro j hj
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => rw [e0]; omega
      | succ j =>
        exact no j hj (fun l hl => ih l (by omega) (by omega))
  obtain ⟨i,hi,prefixOK,miss⟩ := broken
  have exactHere := prefixOK i le_rfl
  have prior : ∀ j < i, d (k+j) ∣ 45045 := by
    intro j hj
    have st := (trans ⟨j,by omega⟩).2.1
    have hs1 := prefixOK j hj.le
    have hs2 := prefixOK (j+1) hj
    have eq : d (k+j) = Nat.gcd (s+j+(if j%2=0 then 3 else 7))
        (Nat.gcd (E j - 3*(if j%2=0 then 3 else 7)) 45045) := by
      rw [← Nat.add_assoc, move] at hs2
      change E (j+1)+3 = E j + Nat.gcd (s+j+(if j%2=0 then 3 else 7))
        (Nat.gcd (E j - 3*(if j%2=0 then 3 else 7)) 45045) at st
      omega
    rw [eq]
    exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have high : ∀ j ≤ i, j%2 = 1 → 3*(k+j)+20 < b (k+j) := by
    intro j hj hp
    have h : 3 * (if j%2=0 then 3 else 7) < E j := (trans ⟨j,by omega⟩).1
    rw [if_neg (by omega)] at h
    rw [prefixOK j hj]
    omega
  let c : ℕ := if i%2=0 then 3 else 7
  let f := E i - 3*c
  let g := Nat.gcd (s+i+c) (Nat.gcd f 45045)
  have cert : 3*c < E i ∧ E (i+1)+3 = E i+g ∧
      (f ∣ 45045 ∨ ∀ x : Fin (f+1),
        x.val ∣ f → Nat.gcd x.val 45045 = g → x.val ≠ g →
          (i,f,x.val) ∈ exceptions) := trans ⟨i,hi⟩
  obtain ⟨pos,stepE,checked⟩ := cert
  have hf : 0 < f := Nat.sub_pos_of_lt pos
  have he : b (k+i) = f + 3*(k+i+c) := by dsimp [f]; omega
  have hd : d (k+i) = Nat.gcd (k+i+c) f := by
    have idx : (if (k+i+2)%2=0 then k+i+2+5 else k+i+2+1) = k+i+c := by
      unfold c
      split_ifs <;> omega
    have hb : b (k+i+1) = b (k+i) + Nat.gcd (k+i+c) (b (k+i)) := by
      rw [b, ← idx]
      split <;> rfl
    unfold d
    rw [hb,Nat.add_sub_cancel_left,he,Nat.gcd_add_mul_right_right]
  have hh : Nat.gcd (d (k+i)) 45045 = g := by
    rw [hd,Nat.gcd_assoc]
    exact ((hmod.add_right i).add_right c |>.of_dvd (Nat.gcd_dvd_right f 45045)).gcd_eq
  have ne : d (k+i) ≠ g := by
    intro h
    have hstep := move (k+i)
    apply miss
    rw [← Nat.add_assoc]; omega
  have dvd : d (k+i) ∣ f := hd ▸ Nat.gcd_dvd_right _ _
  rcases checked with div | ok
  · exact (ne ((Nat.gcd_eq_left (dvd.trans div)).symm.trans hh)).elim
  have hle := Nat.le_of_dvd hf dvd
  exact ⟨i,f,ok ⟨d (k+i),by omega⟩ dvd hh ne,by change b (k+i) = 3*(k+i+c)+f; omega,
    prior,high⟩

/-- Departure at offset four or five. -/
def H1 : Prop :=
  ∀ k u i f : ℕ, k%2574 = 177 → 3 ≤ u → u%2 = 1 →
    k+6 = u*d (k-1) → b k = 3*(k+6) →
    (i,f,d (k+i)) ∈ ([
      (4,31,31), (5,17,17)] : List (ℕ × ℕ × ℕ)) →
    b (k+i) = 3*(k+i+(if i%2=0 then 3 else 7))+f →
    (∀ j < i, d (k+j) ∣ 45045) →
    (∀ j ≤ i, j%2 = 1 → 3*(k+j)+20 < b (k+j)) →
    ∃ r : ℕ, i < r ∧ r%2 = 1 ∧ 6*r+24 ≤ k ∧ b (k+r) ≤ 3*(k+r)+20

/-- First departure at a later offset. -/
def H2 : Prop :=
  ∀ k u i f : ℕ, k%2574 = 177 → 3 ≤ u → u%2 = 1 →
    k+6 = u*d (k-1) → b k = 3*(k+6) →
    (i,f,d (k+i)) ∈ ([
      (8,25,25), (8,29,29), (10,29,29), (12,17,17), (12,23,23),
      (13,25,25), (14,19,19), (14,37,37), (15,23,23), (16,19,19),
      (17,19,19), (18,17,17), (18,19,19), (18,23,23), (18,29,29),
      (19,51,17), (20,17,17), (20,19,19), (20,25,25), (20,61,61),
      (21,47,47), (22,29,29), (22,57,19), (23,43,43), (24,17,17),
      (24,53,53), (28,51,17), (29,37,37), (30,17,17), (30,47,47),
      (32,43,43), (33,29,29), (38,31,31), (39,17,17), (42,23,23),
      (44,19,19)] : List (ℕ × ℕ × ℕ)) →
    b (k+i) = 3*(k+i+(if i%2=0 then 3 else 7))+f →
    (∀ j < i, d (k+j) ∣ 45045) →
    (∀ j ≤ i, j%2 = 1 → 3*(k+j)+20 < b (k+j)) →
    ∃ r : ℕ, i < r ∧ r%2 = 1 ∧ 6*r+24 ≤ k ∧ b (k+r) ≤ 3*(k+r)+20

theorem main : H1 → H2 → OMA.R_oeis_a213537_R2_H1_R1_H2_R2.H1 := by
  intro early late k u hk h11 hu ho hprod start
  have modk : k%2574 = 177 := by omega
  have finish : ∀ r : ℕ, b (k+r) ≤ 3*(k+r)+20 →
      (∑ j ∈ range r, (d (k+j) - 1)) ≤ 2*r+2 := by
    intro r h
    have := total k r
    omega
  rcases walk k modk start with ⟨r,odd,_,lim,hr⟩ | ⟨i,f,mem,e,prior,high⟩
  · exact ⟨r,odd,lim,finish r hr⟩
  have split : (i,f,d (k+i)) ∈ ([(4,31,31),(5,17,17)] : List (ℕ × ℕ × ℕ)) ∨
      (i,f,d (k+i)) ∈ ([
      (8,25,25), (8,29,29), (10,29,29), (12,17,17), (12,23,23),
      (13,25,25), (14,19,19), (14,37,37), (15,23,23), (16,19,19),
      (17,19,19), (18,17,17), (18,19,19), (18,23,23), (18,29,29),
      (19,51,17), (20,17,17), (20,19,19), (20,25,25), (20,61,61),
      (21,47,47), (22,29,29), (22,57,19), (23,43,43), (24,17,17),
      (24,53,53), (28,51,17), (29,37,37), (30,17,17), (30,47,47),
      (32,43,43), (33,29,29), (38,31,31), (39,17,17), (42,23,23),
      (44,19,19)] : List (ℕ × ℕ × ℕ)) :=
    List.mem_append.mp mem
  obtain ⟨r,_,odd,lim,hr⟩ := split.elim
    (fun h => early k u i f modk hu ho hprod start h e prior high)
    (fun h => late k u i f modk hu ho hprod start h e prior high)
  exact ⟨r,odd,lim,finish r hr⟩

end OMA.R_oeis_a213537_R2_H1_R1_H2_R2_H1_R1

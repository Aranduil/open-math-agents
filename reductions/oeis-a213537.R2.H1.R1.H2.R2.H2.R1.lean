import OMAReductions.R_oeis_a213537_R2_H1_R1_H2_R2

-- Reduction oeis-a213537.R2.H1.R1.H2.R2.H2.R1 of step oeis-a213537.R2.H1.R1.H2.R2.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a213537_R2_H1_R1_H2_R2_H2_R1


open OMA.S_oeis_a213537 Finset

/-!
# First exceptional jumps on the complementary Benstock branch

Sources: https://oeis.org/A213537, https://oeis.org/A213536
This uses the return-time method in @PythonProgrammer77 PR #412328
and the telescoping argument of PR #405233 after @sunidhiashtekar and
@Zihanbubu. This branch uses a different modulus and generates the
excesses by recursion in Lean, without an external table of trajectories.

Write E(i) = b(k+i)-3(k+i). At even i put c = 3, at odd i put c = 7.
While E(i) > 3c, the jump is gcd(k+i+c, E(i)-3c). Project it to its
gcd with M = 9*5*7*11*13*17. Then only k modulo 2M is needed.
The original residues select 1950 out of 6545 positions. The kernel
checks every selected projected trajectory up to its first odd return.
All return in at most 57 steps. At the first difference from the
projection the true jump x divides f = E(i)-3c and gcd(x,M) equals the
predicted jump. For these trajectories that forces x = f and leaves
just seven possible values, 19, 23, 25, 27, 29, 31 and 37. Handling
those departures is the remaining work.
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
set_option maxRecDepth 9000 in
set_option maxHeartbeats 4800000 in
private theorem walk (k : ℕ) (hk : k % 234 = 177)
    (h11 : ¬ 11 ∣ k+10) (halt : 7 ∣ k+7 ∨ 7 ∣ k+12 ∨ 17 ∣ k+9)
    (start : b k = 3*(k+6)) :
    (∃ r : ℕ, r%2 = 1 ∧ r ≤ 57 ∧ 6*r+24 ≤ k ∧ b (k+r) ≤ 3*(k+r)+20) ∨
    (∃ i f : ℕ, (i,f,d (k+i)) ∈ ([
      (6,23,23), (7,19,19), (8,19,19), (8,29,29), (10,19,19),
      (10,25,25), (10,29,29), (12,19,19), (12,31,31), (14,19,19),
      (14,37,37), (15,19,19), (15,23,23), (16,19,19), (16,23,23),
      (16,29,29), (16,31,31), (17,19,19), (17,29,29), (18,19,19),
      (18,23,23), (18,27,27), (18,29,29), (19,19,19), (20,19,19),
      (20,25,25), (20,29,29), (20,31,31), (20,37,37), (21,23,23),
      (22,29,29), (22,31,31), (23,19,19), (24,19,19), (24,23,23),
      (24,29,29), (26,19,19), (26,25,25), (26,29,29), (28,19,19),
      (28,29,29), (28,31,31), (30,19,19), (30,23,23), (32,19,19),
      (32,29,29), (32,37,37), (33,23,23), (34,19,19), (35,29,29),
      (36,19,19), (36,23,23), (38,19,19), (38,37,37), (39,23,23),
      (41,19,19), (42,19,19), (42,29,29), (44,25,25), (46,29,29)] : List (ℕ × ℕ × ℕ)) ∧
      b (k+i) = 3*(k+i+(if i%2=0 then 3 else 7))+f ∧
      (∀ j < i, d (k+j) ∣ 765765) ∧
      (∀ j ≤ i, j%2 = 1 → 3*(k+j)+20 < b (k+j))) := by
  let exceptions : List (ℕ × ℕ × ℕ) := [
      (6,23,23), (7,19,19), (8,19,19), (8,29,29), (10,19,19),
      (10,25,25), (10,29,29), (12,19,19), (12,31,31), (14,19,19),
      (14,37,37), (15,19,19), (15,23,23), (16,19,19), (16,23,23),
      (16,29,29), (16,31,31), (17,19,19), (17,29,29), (18,19,19),
      (18,23,23), (18,27,27), (18,29,29), (19,19,19), (20,19,19),
      (20,25,25), (20,29,29), (20,31,31), (20,37,37), (21,23,23),
      (22,29,29), (22,31,31), (23,19,19), (24,19,19), (24,23,23),
      (24,29,29), (26,19,19), (26,25,25), (26,29,29), (28,19,19),
      (28,29,29), (28,31,31), (30,19,19), (30,23,23), (32,19,19),
      (32,29,29), (32,37,37), (33,23,23), (34,19,19), (35,29,29),
      (36,19,19), (36,23,23), (38,19,19), (38,37,37), (39,23,23),
      (41,19,19), (42,19,19), (42,29,29), (44,25,25), (46,29,29)]
  let traceE := fun (s i : ℕ) => Nat.rec (motive := fun _ => ℕ) 18
      (fun j e =>
        let c := if j % 2 = 0 then 3 else 7
        e + Nat.gcd (s+j+c) (Nat.gcd (e-3*c) 765765) - 3) i
  have audit : ∀ a : Fin 17, ∀ t : Fin 385,
      let s := 177 + 234 * (a.val * 385 + t.val)
      s % 11 ≠ 1 → (s % 7 = 0 ∨ s % 7 = 2 ∨ s % 17 = 8) →
      ∃ w : Fin 29, let r := 2 * w.val + 1
      let E := traceE s
      E r ≤ 20 ∧
      ∀ j : Fin r,
        let c := if j.val % 2 = 0 then 3 else 7
        let f := E j.val - 3*c
        let g := Nat.gcd (s + j.val + c) (Nat.gcd f 765765)
        3*c < E j.val ∧
          (f ∣ 765765 ∨ ∀ x : Fin (f+1),
            x.val ∣ f → Nat.gcd x.val 765765 = g → x.val ≠ g →
              (j.val,f,x.val) ∈ exceptions) := by
    dsimp only [traceE, exceptions]
    decide +kernel
  let y := (k / 234) % 6545
  let a : Fin 17 := ⟨y / 385,by unfold y; omega⟩
  let t : Fin 385 := ⟨y % 385,Nat.mod_lt _ (by decide)⟩
  let s := 177 + 234 * (a.val * 385 + t.val)
  have hs : s = k % 1531530 := by
    clear * - hk
    dsimp [s,a,t,y]
    omega
  have hmod : k ≡ s [MOD 765765] := by
    rw [hs]
    exact (Nat.mod_mod_of_dvd k (show 765765 ∣ 1531530 by decide)).symm
  have h₁ : s%11 ≠ 1 := by
    rw [hs, Nat.mod_mod_of_dvd _ (show 11 ∣ 1531530 by decide)]
    clear * - h11
    omega
  have h₂ : s%7 = 0 ∨ s%7 = 2 ∨ s%17 = 8 := by
    rw [hs, Nat.mod_mod_of_dvd _ (show 7 ∣ 1531530 by decide),
      Nat.mod_mod_of_dvd _ (show 17 ∣ 1531530 by decide)]
    clear * - halt
    rcases halt with h|h|h
    · left; omega
    · right; left; omega
    · right; right; omega
  obtain ⟨w,er,trans⟩ := audit a t h₁ h₂
  have size : 366 ≤ k := by clear * - hk h11; omega
  have parity : k%2 = 1 := by clear * - hk; omega
  clear h₁ h₂ h11 halt hk hs
  let r := 2*w.val+1
  let E := traceE s
  have e0 : E 0 = 18 := rfl
  change E r ≤ 20 at er
  have jump (j : ℕ) (hj : j < r) :
      3*(if j%2=0 then 3 else 7) < E j ∧
      E (j+1)+3 = E j + Nat.gcd (s+j+(if j%2=0 then 3 else 7))
        (Nat.gcd (E j - 3*(if j%2=0 then 3 else 7)) 765765) := by
    have pos : 3*(if j%2=0 then 3 else 7) < E j := (trans ⟨j,hj⟩).1
    refine ⟨pos,?_⟩
    change (E j + Nat.gcd (s+j+(if j%2=0 then 3 else 7))
      (Nat.gcd (E j - 3*(if j%2=0 then 3 else 7)) 765765) - 3) + 3 = _
    exact Nat.sub_add_cancel (by split_ifs at pos <;> omega)
  by_cases all : ∀ j : ℕ, j ≤ r → b (k+j) = 3*(k+j)+E j
  · left
    have odd : r%2=1 := by unfold r; omega
    have cap : r ≤ 57 := by unfold r; omega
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
  have prior : ∀ j < i, d (k+j) ∣ 765765 := by
    intro j hj
    have st := (jump j (by omega)).2
    have hs1 := prefixOK j hj.le
    have hs2 := prefixOK (j+1) hj
    have eq : d (k+j) = Nat.gcd (s+j+(if j%2=0 then 3 else 7))
        (Nat.gcd (E j - 3*(if j%2=0 then 3 else 7)) 765765) := by
      rw [← Nat.add_assoc, move] at hs2
      change E (j+1)+3 = E j + Nat.gcd (s+j+(if j%2=0 then 3 else 7))
        (Nat.gcd (E j - 3*(if j%2=0 then 3 else 7)) 765765) at st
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
  let g := Nat.gcd (s+i+c) (Nat.gcd f 765765)
  have cert : 3*c < E i ∧
      (f ∣ 765765 ∨ ∀ x : Fin (f+1),
        x.val ∣ f → Nat.gcd x.val 765765 = g → x.val ≠ g →
          (i,f,x.val) ∈ exceptions) := trans ⟨i,hi⟩
  obtain ⟨pos,checked⟩ := cert
  have stepE : E (i+1)+3 = E i+g := (jump i hi).2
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
  have hh : Nat.gcd (d (k+i)) 765765 = g := by
    rw [hd,Nat.gcd_assoc]
    exact ((hmod.add_right i).add_right c |>.of_dvd (Nat.gcd_dvd_right f 765765)).gcd_eq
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

/-- First departure up to offset 16. -/
def H1 : Prop :=
  ∀ k u i x : ℕ, k%234 = 177 → ¬ 11 ∣ k+10 →
    (7 ∣ k+7 ∨ 7 ∣ k+12 ∨ 17 ∣ k+9) → 3 ≤ u → u%2 = 1 →
    k+6 = u*d (k-1) → b k = 3*(k+6) →
    (i,x) ∈ ([
      (6,23), (7,19), (8,19), (8,29), (10,19), (10,25), (10,29),
      (12,19), (12,31), (14,19), (14,37), (15,19), (15,23), (16,19),
      (16,23), (16,29), (16,31)] : List (ℕ × ℕ)) →
    b (k+i) = 3*(k+i+(if i%2=0 then 3 else 7))+x → d (k+i) = x →
    (∀ j < i, d (k+j) ∣ 765765) →
    (∀ j ≤ i, j%2 = 1 → 3*(k+j)+20 < b (k+j)) →
    ∃ r : ℕ, i < r ∧ r%2 = 1 ∧ 6*r+24 ≤ k ∧ b (k+r) ≤ 3*(k+r)+20

/-- First departure after offset 16. -/
def H2 : Prop :=
  ∀ k u i x : ℕ, k%234 = 177 → ¬ 11 ∣ k+10 →
    (7 ∣ k+7 ∨ 7 ∣ k+12 ∨ 17 ∣ k+9) → 3 ≤ u → u%2 = 1 →
    k+6 = u*d (k-1) → b k = 3*(k+6) →
    (i,x) ∈ ([
      (17,19), (17,29), (18,19), (18,23), (18,27), (18,29), (19,19),
      (20,19), (20,25), (20,29), (20,31), (20,37), (21,23), (22,29),
      (22,31), (23,19), (24,19), (24,23), (24,29), (26,19), (26,25),
      (26,29), (28,19), (28,29), (28,31), (30,19), (30,23), (32,19),
      (32,29), (32,37), (33,23), (34,19), (35,29), (36,19), (36,23),
      (38,19), (38,37), (39,23), (41,19), (42,19), (42,29), (44,25),
      (46,29)] : List (ℕ × ℕ)) →
    b (k+i) = 3*(k+i+(if i%2=0 then 3 else 7))+x → d (k+i) = x →
    (∀ j < i, d (k+j) ∣ 765765) →
    (∀ j ≤ i, j%2 = 1 → 3*(k+j)+20 < b (k+j)) →
    ∃ r : ℕ, i < r ∧ r%2 = 1 ∧ 6*r+24 ≤ k ∧ b (k+r) ≤ 3*(k+r)+20

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_oeis_a213537_R2_H1_R1_H2_R2.H2 := by
  intro early late k u hk h11 halt hu ho hprod start
  have finish : ∀ r : ℕ, b (k+r) ≤ 3*(k+r)+20 →
      (∑ j ∈ range r, (d (k+j) - 1)) ≤ 2*r+2 := by
    intro r h
    have := total k r
    clear * - h this start
    omega
  rcases walk k hk h11 halt start with ⟨r,odd,_,lim,hr⟩ | ⟨i,f,mem,e,prior,high⟩
  · exact ⟨r,odd,lim,finish r hr⟩
  have check : ∀ q ∈ ([
      (6,23,23), (7,19,19), (8,19,19), (8,29,29), (10,19,19),
      (10,25,25), (10,29,29), (12,19,19), (12,31,31), (14,19,19),
      (14,37,37), (15,19,19), (15,23,23), (16,19,19), (16,23,23),
      (16,29,29), (16,31,31), (17,19,19), (17,29,29), (18,19,19),
      (18,23,23), (18,27,27), (18,29,29), (19,19,19), (20,19,19),
      (20,25,25), (20,29,29), (20,31,31), (20,37,37), (21,23,23),
      (22,29,29), (22,31,31), (23,19,19), (24,19,19), (24,23,23),
      (24,29,29), (26,19,19), (26,25,25), (26,29,29), (28,19,19),
      (28,29,29), (28,31,31), (30,19,19), (30,23,23), (32,19,19),
      (32,29,29), (32,37,37), (33,23,23), (34,19,19), (35,29,29),
      (36,19,19), (36,23,23), (38,19,19), (38,37,37), (39,23,23),
      (41,19,19), (42,19,19), (42,29,29), (44,25,25), (46,29,29)] : List (ℕ × ℕ × ℕ)), q.2.2 = q.2.1 ∧
      ((q.1,q.2.1) ∈ ([
      (6,23), (7,19), (8,19), (8,29), (10,19), (10,25), (10,29),
      (12,19), (12,31), (14,19), (14,37), (15,19), (15,23), (16,19),
      (16,23), (16,29), (16,31)] : List (ℕ × ℕ)) ∨ (q.1,q.2.1) ∈ ([
      (17,19), (17,29), (18,19), (18,23), (18,27), (18,29), (19,19),
      (20,19), (20,25), (20,29), (20,31), (20,37), (21,23), (22,29),
      (22,31), (23,19), (24,19), (24,23), (24,29), (26,19), (26,25),
      (26,29), (28,19), (28,29), (28,31), (30,19), (30,23), (32,19),
      (32,29), (32,37), (33,23), (34,19), (35,29), (36,19), (36,23),
      (38,19), (38,37), (39,23), (41,19), (42,19), (42,29), (44,25),
      (46,29)] : List (ℕ × ℕ))) := by
    decide +kernel
  obtain ⟨hx,split⟩ := check _ mem
  obtain ⟨r,_,odd,lim,hr⟩ := split.elim
    (fun h => early k u i f hk h11 halt hu ho hprod start h e hx prior high)
    (fun h => late k u i f hk h11 halt hu ho hprod start h e hx prior high)
  exact ⟨r,odd,lim,finish r hr⟩

end OMA.R_oeis_a213537_R2_H1_R1_H2_R2_H2_R1

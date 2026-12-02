import OMAStatements.S_oeis_a371916

namespace OMA.TetranacciLocalDrift
open OMA.S_oeis_a371916

private def rep (k : ℕ) := Nat.ofDigits 10 (List.replicate k 1)

private lemma next_rep (k : ℕ) : rep (k+1)=1+10*rep k := by
  simp [rep,List.replicate_succ,Nat.ofDigits_cons]

private lemma rep_scale (k d : ℕ) : Nat.ofDigits 10 (List.replicate k d)=d*rep k := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [List.replicate_succ,Nat.ofDigits_cons,ih,next_rep];ring

private lemma power_rep (k : ℕ) : 9*rep k+1=10^k := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [next_rep,pow_succ,←ih];ring

private lemma rep_mod (k : ℕ) : rep k%9=k%9 := by
  induction k with
  | zero => decide
  | succ k ih => rw [next_rep];omega

private lemma rep_large (k : ℕ) : k≤rep k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [next_rep];omega

private lemma clean_of_word {w : List ℕ} (h : ∀d ∈ w, 0<d ∧ d<10) :
    0 ∉ Nat.digits 10 (Nat.ofDigits 10 w) := by
  have eq := Nat.digits_ofDigits 10 (by decide) w (fun d hd => (h d hd).2)
    (fun hn => Nat.ne_of_gt (h _ (w.getLast_mem hn)).1)
  rw [eq]
  intro z
  exact Nat.lt_irrefl 0 (h 0 z).1

private lemma stripped_shift {y : ℕ} (hp : 0<y) (hc : 0 ∉ Nat.digits 10 y) :
    zeroless (10*y)=y := by
  rw [zeroless,Nat.digits_base_mul (by decide : 1<10) hp]
  simp only [List.filter_cons,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,if_false]
  rw [show (Nat.digits 10 y).filter (· ≠ 0)=Nat.digits 10 y from
    List.filter_eq_self.mpr fun d hd => by
      have hh : d≠0 := by rintro rfl;exact hc hd
      simp [hh], Nat.ofDigits_digits]

private lemma clean_end (k d t : ℕ) (hd : 0<d ∧ d<10) (ht : 0<t ∧ t<10) :
    0 ∉ Nat.digits 10 (100*(d*rep k)+11*t) := by
  have eq : Nat.ofDigits 10 ([t,t]++List.replicate k d) = 100*(d*rep k)+11*t := by
    simp [Nat.ofDigits_cons,rep_scale]
    ring
  rw [←eq]
  apply clean_of_word
  intro x hx
  simp [List.mem_replicate] at hx
  omega

/-- Strictly increasing, arbitrarily large, zeroless local states matching the initial
    residues mod nine can exhibit two successive growing zero-erasing raw sums, even
    after a genuine preceding zero-free update. -/
theorem local_obstruction (M : ℕ) : ∃ A B C D E : ℕ,
    M<A ∧ A<B ∧ B<C ∧ C<D ∧
    A%9=1 ∧ B%9=1 ∧ C%9=1 ∧ D%9=1 ∧
    0 ∉ Nat.digits 10 A ∧ 0 ∉ Nat.digits 10 B ∧ 0 ∉ Nat.digits 10 C ∧
    0 ∉ Nat.digits 10 D ∧ 0 ∉ Nat.digits 10 E ∧
    (E+A+B+C=D) ∧
    (let R := A+B+C+D; let S := B+C+D+zeroless R
     0 ∈ Nat.digits 10 R ∧ 0 ∈ Nat.digits 10 S ∧ R<S) := by
  let k := 9*(M+1)+8
  let H := rep k
  let A := 100*H+11
  let B := 200*H+12
  let C := 400*H+14
  let D := 900*H+73
  let E := 200*H+36
  let Y := 160*H+11
  have hH : k≤H := rep_large k
  have res : H%9=8 := by rw [show H%9=k%9 from rep_mod k];dsimp [k];omega
  have pos : 0<H := by dsimp [k] at hH;omega
  have clean (d u v : ℕ) (hd : 0<d ∧ d<10) (hu : 0<u ∧ u<10) (hv : 0<v ∧ v<10) :
      0 ∉ Nat.digits 10 (100*(d*H)+10*u+v) := by
    have e : Nat.ofDigits 10 ([v,u]++List.replicate k d) = 100*(d*H)+10*u+v := by
      simp [Nat.ofDigits_cons,rep_scale,H]
      ring
    rw [←e]
    apply clean_of_word
    intro x hx
    simp [List.mem_replicate] at hx
    omega
  have wordY : Nat.ofDigits 10 ([1]++List.replicate k 7++[1])=Y := by
    simp [Y,H,Nat.ofDigits_append,Nat.ofDigits_cons,rep_scale,←power_rep]
    ring
  have cleanY : 0 ∉ Nat.digits 10 Y := by
    rw [←wordY]
    apply clean_of_word
    intro d hd
    simp [List.mem_replicate] at hd
    omega
  have R : A+B+C+D=10*Y := by dsimp [A,B,C,D,Y];ring
  have z : zeroless (10*Y)=Y := stripped_shift (by dsimp [Y];omega) cleanY
  refine ⟨A,B,C,D,E,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [A];dsimp [k] at hH;omega
  · dsimp [A,B];omega
  · dsimp [B,C];omega
  · dsimp [C,D];omega
  · dsimp [A];omega
  · dsimp [B];omega
  · dsimp [C];omega
  · dsimp [D];omega
  · convert clean 1 1 1 (by decide) (by decide) (by decide) using 2 <;> dsimp [A] <;> ring
  · convert clean 2 1 2 (by decide) (by decide) (by decide) using 2 <;> dsimp [B] <;> ring
  · convert clean 4 1 4 (by decide) (by decide) (by decide) using 2 <;> dsimp [C] <;> ring
  · convert clean 9 7 3 (by decide) (by decide) (by decide) using 2 <;> dsimp [D] <;> ring
  · convert clean 2 3 6 (by decide) (by decide) (by decide) using 2 <;> dsimp [E] <;> ring
  · dsimp [E,A,B,C,D];ring
  · dsimp only
    rw [R,z]
    have S : B+C+D+Y=10*(166*H+11) := by dsimp [B,C,D,Y];ring
    rw [S,Nat.digits_base_mul (by decide : 1<10) (by dsimp [Y];omega : 0<Y),
      Nat.digits_base_mul (by decide : 1<10) (by omega : 0<166*H+11)]
    simp [Y]
    omega
end OMA.TetranacciLocalDrift

import OMAStatements.S_oeis_a356992

/-!
Proof of all five registered A356992 plateau assertions.
Credit: @CubeJerry, assisted by Codex (GPT-6.2 Astra).

The underlying A356988 interval description is Peter Bala's 2022 result;
its proof from the defining recurrence is reproduced below. The sixfold
complement composition is evaluated in Fibonacci intervals. These formulas
then identify every maximal plateau of both a(n) and n-a(n), including the
exceptional initial plateau and the excluded initial run of ones.
-/


/-!
The plateau and ramp description of A356988 is due to Peter Bala,
Notes on A356988, September 27, 2022, https://oeis.org/A356988/a356988.pdf.
We formalize the known base theorem for applications to the open derived
sequence claims A356995 and A356992.
-/

namespace Ramp
open Nat (fib)
variable (b : ℕ → ℕ)
  (rec : ∀ n, 2 ≤ n → b n = n - b (b (n - b (b (b (n-1))))))
  (h1 : b 1 = 1)
include rec

-- On a Fibonacci interval b is a line capped at the left endpoint.

lemma extend (u v : ℕ) (hv : 0 < v) (huv : u ≤ v)
    (a0 : ∀ x, u+v ≤ x → x ≤ u+2*v → b x = min (x-u) (u+v))
    (a1 : ∀ x, u+2*v ≤ x → x ≤ 2*u+3*v → b x = min (x-v) (u+2*v)) :
    ∀ x, 2*u+3*v ≤ x → x ≤ 3*u+5*v → b x = min (x-(u+v)) (2*u+3*v) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro lo hi
    by_cases e : x=2*u+3*v
    · have := a1 x (by omega) (by omega)
      omega
    have w := ih (x-1) (by omega) (by omega) (by omega)
    have p := a1 (b (x-1)) (by omega) (by omega)
    have q := a0 (b (b (x-1))) (by omega) (by omega)
    let d := x-b (b (b (x-1)))
    have g := rec x (by omega)
    change b x = x-b (b d) at g
    by_cases hd : d ≤ 2*u+3*v
    · have i := a1 d (by unfold d; omega) hd
      have j := a0 (b d) (by unfold d at *; omega) (by omega)
      unfold d at *
      omega
    · have i := ih d (by unfold d; omega) (by omega) (by unfold d; omega)
      have j := a1 (b d) (by omega) (by unfold d at *; omega)
      unfold d at *
      omega

include h1
lemma small : b 2=1 ∧ b 3=2 ∧ b 4=3 ∧ b 5=3 := by
  have h2 := rec 2 (by decide)
  norm_num [h1] at h2
  have h3 := rec 3 (by decide)
  norm_num [h1,h2] at h3
  have h4 := rec 4 (by decide)
  norm_num [h1,h2,h3] at h4
  have h5 := rec 5 (by decide)
  norm_num [h1,h2,h3,h4] at h5
  exact ⟨h2,h3,h4,h5⟩

omit rec h1 in
lemma linear (k : ℕ) :
    fib (k+2)=fib k+fib (k+1) ∧ fib (k+3)=fib k+2*fib (k+1) ∧
    fib (k+4)=2*fib k+3*fib (k+1) ∧ fib (k+5)=3*fib k+5*fib (k+1) ∧
    fib (k+6)=5*fib k+8*fib (k+1) ∧ fib (k+7)=8*fib k+13*fib (k+1) := by
  have h := Nat.fib_add_two (n:=k)
  have i := Nat.fib_add_two (n:=(k+1))
  have j := Nat.fib_add_two (n:=(k+2))
  have l := Nat.fib_add_two (n:=(k+3))
  have m := Nat.fib_add_two (n:=(k+4))
  have n := Nat.fib_add_two (n:=(k+5))
  simp only [Nat.add_assoc,Nat.reduceAdd] at i j l m n
  omega


lemma rule (k : ℕ) :
    ∀ x, fib (k+2) ≤ x → x ≤ fib (k+3) → b x = min (x-fib k) (fib (k+2)) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    intro x l h
    change 1 ≤ x at l
    change x ≤ 2 at h
    have := small b rec h1
    interval_cases x <;> norm_num [Nat.fib_add_two] <;> omega
  | one =>
    intro x l h
    change 2 ≤ x at l
    change x ≤ 3 at h
    have := small b rec h1
    interval_cases x <;> norm_num [Nat.fib_add_two] <;> omega
  | more k h0 h1 =>
    obtain ⟨f2,f3,f4,f5,_⟩ := linear k
    simp only [Nat.add_assoc,Nat.reduceAdd,f2,f3,f4,f5] at h0 h1 ⊢
    exact extend b rec _ _ (Nat.fib_pos.mpr (by omega)) Nat.fib_le_fib_succ h0 h1


open OMA.S_oeis_a356992

omit rec h1 in
lemma six_of_chain (b : ℕ → ℕ) (n x1 x2 x3 x4 x5 x6 : ℕ)
    (h1 : n - b n = x1) (h2 : n - b x1 = x2)
    (h3 : n - b x2 = x3) (h4 : n - b x3 = x4)
    (h5 : n - b x4 = x5) (h6 : n - b x5 = x6) : a b n = x6 := by
  dsimp [a]
  rw [h1, h2, h3, h4, h5, h6]

set_option maxHeartbeats 1800000 in
lemma composite (k n : ℕ) (l : 2*fib (k+4) ≤ n) (h : n ≤ 2*fib (k+5)) :
    a b n = max (fib (k+2)+fib (k+4)) (n-fib (k+4)) := by
  have p := rule b rec h1 (k+1)
  have q := rule b rec h1 (k+2)
  have r := rule b rec h1 (k+3)
  have s := rule b rec h1 (k+4)
  have le := Nat.fib_le_fib_succ (n:=k)
  obtain ⟨f2,f3,f4,f5,f6,f7⟩ := linear k
  simp only [Nat.add_assoc,Nat.reduceAdd,f2,f3,f4,f5,f6,f7] at l h p q r s ⊢
  clear rec
  clear f2 f3 f4 f5 f6 f7
  generalize fib k = u, fib (k+1) = v at *
  have rm : ∀ x, u+2*v ≤ x → x ≤ u+3*v → b x = x-v := by
    intro x hx hy
    have := p x (by omega) (by omega)
    omega
  have p0 : ∀ x, u+3*v ≤ x → x ≤ 2*u+3*v → b x = u+2*v := by
    intro x hx hy
    have := p x (by omega) (by omega)
    omega
  have r0 : ∀ x, 2*u+3*v ≤ x → x ≤ 3*u+4*v → b x = x-u-v := by
    intro x hx hy
    have := q x (by omega) (by omega)
    omega
  have p1 : ∀ x, 3*u+4*v ≤ x → x ≤ 3*u+5*v → b x = 2*u+3*v := by
    intro x hx hy
    have := q x (by omega) (by omega)
    omega
  have r1 : ∀ x, 3*u+5*v ≤ x → x ≤ 4*u+7*v → b x = x-u-2*v := by
    intro x hx hy
    have := r x (by omega) (by omega)
    omega
  have p2 : ∀ x, 4*u+7*v ≤ x → x ≤ 5*u+8*v → b x = 3*u+5*v := by
    intro x hx hy
    have := r x (by omega) (by omega)
    omega
  have r2 : ∀ x, 5*u+8*v ≤ x → x ≤ 7*u+11*v → b x = x-2*u-3*v := by
    intro x hx hy
    have := s x (by omega) (by omega)
    omega
  clear p q r s
  have cases : n ≤ 4*u+7*v ∨
    (4*u+7*v ≤ n ∧ n ≤ 5*u+7*v) ∨
    (5*u+7*v ≤ n ∧ n ≤ 4*u+8*v) ∨
    (4*u+8*v ≤ n ∧ n ≤ 5*u+8*v) ∨
    (5*u+8*v ≤ n ∧ n ≤ 5*u+9*v) ∨
    (5*u+9*v ≤ n ∧ n ≤ 6*u+9*v) ∨ 6*u+9*v ≤ n := by omega
  rcases cases with e|e|e|e|e|e|e
  · apply six_of_chain b n (u+2*v) (n-u-v) (2*u+3*v) (n-u-2*v) (n-2*u-3*v)
    · rw [r1] <;> omega
    · rw [rm] <;> omega
    · rw [r1] <;> omega
    · rw [p0] <;> omega
    · rw [p1] <;> omega
    · rw [r0] <;> omega
  · apply six_of_chain b n (n-3*u-5*v) (3*u+6*v) (n-2*u-4*v) (3*u+5*v) (n-2*u-3*v)
    · rw [p2] <;> omega
    · rw [rm] <;> omega
    · rw [r1] <;> omega
    · rw [r0] <;> omega
    · rw [p1] <;> omega
    · rw [r0] <;> omega
  · apply six_of_chain b n (n-3*u-5*v) (3*u+6*v) (n-2*u-4*v) (3*u+5*v) (n-2*u-3*v)
    · rw [p2] <;> omega
    · rw [rm] <;> omega
    · rw [r1] <;> omega
    · rw [r0] <;> omega
    · rw [p1] <;> omega
    · rw [p1] <;> omega
  · apply six_of_chain b n (n-3*u-5*v) (n-u-2*v) (2*u+4*v) (n-u-3*v) (2*u+5*v)
    · rw [p2] <;> omega
    · rw [p0] <;> omega
    · rw [r1] <;> omega
    · rw [r0] <;> omega
    · rw [r1] <;> omega
    · rw [p1] <;> omega
  · apply six_of_chain b n (2*u+3*v) (n-u-2*v) (2*u+4*v) (n-u-3*v) (2*u+5*v)
    · rw [r2] <;> omega
    · rw [p0] <;> omega
    · rw [r1] <;> omega
    · rw [r0] <;> omega
    · rw [r1] <;> omega
    · rw [p1] <;> omega
  · apply six_of_chain b n (2*u+3*v) (n-u-2*v) (n-3*u-5*v) (4*u+6*v) (n-3*u-4*v)
    · rw [r2] <;> omega
    · rw [p0] <;> omega
    · rw [p2] <;> omega
    · rw [r0] <;> omega
    · rw [r1] <;> omega
    · rw [p1] <;> omega
  · apply six_of_chain b n (2*u+3*v) (n-u-2*v) (n-3*u-5*v) (n-2*u-3*v) (3*u+5*v)
    · rw [r2] <;> omega
    · rw [p0] <;> omega
    · rw [p2] <;> omega
    · rw [p1] <;> omega
    · rw [r1] <;> omega
    · rw [p1] <;> omega

end Ramp

namespace A356992Proof
open OMA.S_oeis_a356992
def S (k : ℕ) : ℕ := if k = 0 then 5 else 2 * Nat.fib (k+4)
def D (k : ℕ) : ℕ := Nat.fib (k+4)
def H (k : ℕ) : ℕ := Nat.fib (k+2) + Nat.fib (k+4)
def E (k : ℕ) : ℕ := H k + D k

lemma lucas_eq_fib (k : ℕ) : lucas (k+1) = Nat.fib k + Nat.fib (k+2) := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k h0 h1 =>
    rw [show k+2+1 = (k+1)+2 by omega, lucas]
    rw [h0, h1]
    simp only [Nat.fib_add_two]
    omega

lemma H_eq_lucas (k : ℕ) : H k = lucas (k+3) := by
  simpa only [H, Nat.add_assoc] using (lucas_eq_fib (k+2)).symm

lemma E_eq_a013655 (k : ℕ) : E k = a013655 (k+3) := by
  simp only [a013655, E, D, H_eq_lucas, Nat.add_assoc]
  norm_num only
  omega

lemma S_zero : S 0 = 5 := by decide
lemma H_zero : H 0 = 4 := by decide


lemma S_succ (k : ℕ) : S (k+1) = H (k+1) + D k := by
  have f := Ramp.linear k
  simp only [S,Nat.succ_ne_zero,if_false,H,D,Nat.add_assoc,Nat.reduceAdd]
  omega

lemma S_lt_E (k : ℕ) : S k < E k := by
  have := Nat.fib_pos.mpr (show 0<k+2 by omega)
  cases k with
  | zero => decide
  | succ k => simp only [S_succ,E,H,D]; have := Ramp.linear k; simp only [Nat.add_assoc,Nat.reduceAdd] at *; omega

lemma E_lt_S_succ (k : ℕ) : E k < S (k+1) := by
  have := Nat.fib_pos.mpr (show 0<k+1 by omega)
  have f := Ramp.linear k
  simp only [S_succ,E,H,D,Nat.add_assoc,Nat.reduceAdd]
  omega

lemma S_ge_five (k : ℕ) : 5 ≤ S k := by
  induction k with
  | zero => decide
  | succ k ih => have q := S_lt_E k; have := E_lt_S_succ k; omega

lemma H_le_S (k : ℕ) : H k ≤ S k := by
  cases k with
  | zero => decide
  | succ k => rw [S_succ];omega

lemma exists_region (n : ℕ) (hn : 5 ≤ n) : ∃ k, S k ≤ n ∧ n < S (k+1) := by
  induction n,hn using Nat.le_induction with
  | base => exact ⟨0,by decide,by decide⟩
  | succ n _ ih =>
    obtain ⟨k,h,g⟩ := ih
    by_cases e : n+1 < S (k+1)
    · exact ⟨k,by omega,e⟩
    · have := S_lt_E (k+1)
      have u := E_lt_S_succ (k+1)
      exact ⟨k+1,by omega,by omega⟩

lemma overlap {f : ℕ → ℕ} {a b c d : ℕ}
    (u : IsPlateau f 2 a b) (v : IsPlateau f 2 c d) (l : a ≤ d) (h : c ≤ b) :
    a=c ∧ b=d := by
  unfold IsPlateau at *
  grind

def complement (f : ℕ → ℕ) (n : ℕ) : ℕ := n-f n

section Shape

variable (f : ℕ → ℕ)
  (sm : ∀ n, 2 ≤ n → n ≤ 5 → f n = n-1)
  (pl : ∀ k n, S k ≤ n → n ≤ E k → f n = H k)
  (rp : ∀ k n, E k ≤ n → n ≤ S (k+1) → f n = n-D k)

include sm pl rp


lemma f_slow (n : ℕ) (hn : 2 ≤ n) : f (n+1) = f n ∨ f (n+1) = f n + 1 := by
  by_cases h : n<5
  · rw [sm n hn (by omega),sm (n+1) (by omega) (by omega)]
    omega
  obtain ⟨k,l,r⟩ := exists_region n (by omega)
  by_cases e : n<E k
  · rw [pl k n l (by omega),pl k (n+1) (by omega) e];simp
  · have : E k=H k+D k := rfl
    rw [rp k n (by omega) r.le,rp k (n+1) (by omega) r]
    omega

lemma plateau_of_k (k : ℕ) : IsPlateau f 2 (S k) (E k) := by
  have l := S_lt_E k
  have g := S_ge_five k
  have u := E_lt_S_succ k
  have y : E k = H k+D k := rfl
  refine ⟨by omega,l,fun i a b => (pl k i a b).trans (pl k _ le_rfl l.le).symm,?_,?_⟩
  · intro _
    rw [pl k _ le_rfl l.le]
    cases k with
    | zero => rw [S_zero,H_zero,sm _ (by omega) (by omega)];decide
    | succ j =>
      have := E_lt_S_succ j
      have a := S_succ j
      rw [rp j _ (by omega) (by omega)]
      change E j < S (j+1) at this
      unfold E at this
      omega
  · rw [pl k _ le_rfl l.le,rp k _ (by omega) u]
    omega

lemma plateau_classification {s e : ℕ} (hp : IsPlateau f 2 s e) :
    ∃ k, s=S k ∧ e=E k := by
  have ⟨a,h,c,_,_⟩ := hp
  have z := c (s+1) (by omega) h
  by_cases l : s<5
  · rw [sm _ (by omega) (by omega),sm _ a (by omega)] at z
    omega
  obtain ⟨k,p,q⟩ := exists_region s (by omega)
  refine ⟨k,overlap hp (plateau_of_k f sm pl rp k) ?_ (by omega)⟩
  by_contra! m
  have y : E k = H k+D k := rfl
  rw [rp k _ (by omega) q,rp k _ m.le q.le] at z
  omega

lemma complement_on_ramp (k n : ℕ) (hn : E k ≤ n) (hn' : n ≤ S (k+1)) :
    complement f n = D k := by
  unfold complement
  rw [rp k n hn hn']
  unfold E at hn
  omega

lemma complement_plateau_of_k (k : ℕ) : IsPlateau (complement f) 2 (E k) (S (k+1)) := by
  have l := S_lt_E k
  have g := S_ge_five k
  have u := E_lt_S_succ k
  have y : E k = H k+D k := rfl
  refine ⟨by omega,u,?_,?_,?_⟩
  · intro i a b
    rw [complement_on_ramp f sm pl rp k i a b,complement_on_ramp f sm pl rp k _ le_rfl u.le]
  · intro _
    rw [complement_on_ramp f sm pl rp k _ le_rfl u.le]
    unfold complement
    rw [pl k _ (by omega) (by omega)]
    have := H_le_S k
    omega
  · rw [complement_on_ramp f sm pl rp k _ le_rfl u.le]
    unfold complement
    rw [pl (k+1) _ (by omega) (S_lt_E _), S_succ]
    omega

lemma complement_plateau_classification {s e : ℕ} (hs : 2 < s)
    (hp : IsPlateau (complement f) 2 s e) : ∃ k, s=E k ∧ e=S (k+1) := by
  have z := hp.2.2.2.1 hs
  unfold complement at z
  by_cases l : s≤5
  · rw [sm _ (by omega) (by omega),sm _ (by omega) l] at z;omega
  obtain ⟨k,p,q⟩ := exists_region s (by omega)
  have a := hp.2.1
  refine ⟨k,overlap hp (complement_plateau_of_k f sm pl rp k) q.le ?_⟩
  by_contra! m
  have c := hp.2.2.1 (s+1) (by omega) a
  unfold complement at c
  rw [pl k _ (by omega) (by omega),pl k s p (by omega)] at c
  have := H_le_S k
  omega

lemma consequences :
    (∀ n, 2 ≤ n → f (n+1) = f n ∨ f (n+1) = f n+1) ∧
    {h | ∃ s e, IsPlateau f 2 s e ∧ f s = h} = {h | ∃ k, 3 ≤ k ∧ h=lucas k} ∧
    {e | ∃ s, IsPlateau f 2 s e} = {e | ∃ k, 3 ≤ k ∧ e=a013655 k} ∧
    {s | ∃ e, IsPlateau f 2 s e} = {s | s=5 ∨ ∃ k, 5 ≤ k ∧ s=2*Nat.fib k} ∧
    {h | ∃ s e, 2<s ∧ IsPlateau (fun n => n-f n) 2 s e ∧ s-f s=h} =
      {h | ∃ k, 4 ≤ k ∧ h=Nat.fib k} := by
  refine ⟨f_slow f sm pl rp, ?_, ?_, ?_, ?_⟩
  · ext h
    constructor
    · rintro ⟨s,e,hp,hv⟩
      obtain ⟨k,rfl,rfl⟩ := plateau_classification f sm pl rp hp
      have hf := pl k (S k) le_rfl (S_lt_E k).le
      exact ⟨k+3,by omega, by rw [← hv,hf,H_eq_lucas]⟩
    · rintro ⟨k,hk,rfl⟩
      have heq : k-3+3=k := by omega
      refine ⟨S (k-3),E (k-3),plateau_of_k f sm pl rp (k-3),?_⟩
      rw [pl (k-3) (S (k-3)) le_rfl (S_lt_E (k-3)).le, H_eq_lucas, heq]
  · ext e
    constructor
    · rintro ⟨s,hp⟩
      obtain ⟨k,rfl,rfl⟩ := plateau_classification f sm pl rp hp
      exact ⟨k+3,by omega,E_eq_a013655 k⟩
    · rintro ⟨k,hk,rfl⟩
      have heq : k-3+3=k := by omega
      have hE : E (k-3)=a013655 k := by rw [E_eq_a013655,heq]
      exact ⟨S (k-3),hE ▸ plateau_of_k f sm pl rp (k-3)⟩
  · ext s
    constructor
    · rintro ⟨e,hp⟩
      obtain ⟨k,rfl,rfl⟩ := plateau_classification f sm pl rp hp
      by_cases hk : k=0
      · left; subst k; exact S_zero
      · exact Or.inr ⟨k+4,by omega,by simp only [S,hk,↓reduceIte]⟩
    · rintro (rfl | ⟨k,hk,rfl⟩)
      · exact ⟨E 0,S_zero ▸ plateau_of_k f sm pl rp 0⟩
      · have hS : S (k-4)=2*Nat.fib k := by
          simp only [S,show k-4 ≠ 0 by omega,↓reduceIte,show k-4+4=k by omega]
        exact ⟨E (k-4),hS ▸ plateau_of_k f sm pl rp (k-4)⟩
  · ext h
    constructor
    · rintro ⟨s,e,hs,hp,hv⟩
      obtain ⟨k,rfl,rfl⟩ := complement_plateau_classification f sm pl rp hs hp
      have hf := complement_on_ramp f sm pl rp k (E k) le_rfl (E_lt_S_succ k).le
      exact ⟨k+4,by omega,by simpa only [complement,D,hv] using hf⟩
    · rintro ⟨k,hk,rfl⟩
      have hE := S_lt_E (k-4)
      have hS := S_ge_five (k-4)
      refine ⟨E (k-4),S (k-4+1),by omega,
        complement_plateau_of_k f sm pl rp (k-4),?_⟩
      have hf := complement_on_ramp f sm pl rp (k-4) (E (k-4)) le_rfl (E_lt_S_succ (k-4)).le
      simpa only [complement,D,show k-4+4=k by omega] using hf


end Shape
end A356992Proof

open A356992Proof OMA.S_oeis_a356992 in
theorem OMA.solution : type_of% @OMA.S_oeis_a356992.main := by
  intro b h1 rec
  have sm : ∀ n, 2 ≤ n → n ≤ 5 → a b n = n-1 := by
    intro n l h
    obtain ⟨u,v,w,z⟩ := Ramp.small b rec h1
    interval_cases n <;> norm_num [a,h1,u,v,w,z]
  apply consequences (a b) sm
  · intro k n l h
    by_cases t : n≤5
    · cases k with
      | zero => rw [S_zero] at l;rw [sm n (by omega) t,H_zero];omega
      | succ k => have y := S_ge_five k; have := S_lt_E k; have p := E_lt_S_succ k;omega
    have u := E_lt_S_succ k
    unfold E H D at h u
    simp only [S,Nat.succ_ne_zero,if_false,Nat.add_assoc,Nat.reduceAdd] at l u
    rw [Ramp.composite b rec h1 k n (by
      split at l
      · subst k; change 6≤n; omega
      · omega) (by omega)]
    unfold H
    omega
  · intro k n l h
    have := S_lt_E k
    unfold E H D at l this
    simp only [S,Nat.succ_ne_zero,if_false,Nat.add_assoc,Nat.reduceAdd] at h this
    rw [Ramp.composite b rec h1 k n (by split at this <;> omega) (by simpa only [Nat.add_assoc] using h)]
    unfold D;omega

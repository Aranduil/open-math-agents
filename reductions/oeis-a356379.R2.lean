import OMAStatements.S_oeis_a356379
import Mathlib.Tactic

/-!
The predecessor, injection, tail and birth lemmas, and pow_gap, are taken from
Samuel Michelich's LORI reduction (PR 202482, commit a32daedb73d6ec9dfce29c3040e01cd677c28947).
The new argument tracks modular doubling and certifies successive right and left runs.
For defect D = 3, 4 or 5, let r count right moves, l count left moves and N be the
row at the switch. A diagonal hit requires D*2^r + u = 2*N+3 and u*2^l = N+l.
Eliminating the switch column u gives D*2^r+2*l = 3 modulo 2^(l+1)-1.
The Mersenne modulus forces l <= 3. Only five nonzero-left-run residue classes
remain. These families and the original right runs are removed from H1-H3.
-/
namespace OMA.R_oeis_a356379_R2

open OMA.S_oeis_a356379

lemma step (n i : ℕ) : row (n+1) i = row n ((if i < 2*n then if i%2 = 0 then i/2 else n+1+i/2 else i+1)) := by
  simp only [row, pick]
  split <;> (try split) <;> rfl

theorem previous_ne (n i : ℕ) : (if i < 2*n then if i%2 = 0 then i/2 else n+1+i/2 else i+1) ≠ n := by
  split <;> (try split) <;> omega

theorem previous_injective (n : ℕ) : Function.Injective (fun i : ℕ => if i < 2*n then if i%2 = 0 then i/2 else n+1+i/2 else i+1) := by
  intro i j he
  by_cases hi : i < 2*n <;> by_cases hj : j < 2*n <;>
    by_cases hpi : i%2 = 0 <;> by_cases hpj : j%2 = 0 <;>
    simp [hi, hj, hpi, hpj] at he <;> omega

theorem row_injective (n : ℕ) : Function.Injective (row n) := by
  induction n with
  | zero => intro i j h; simp [row] at h; omega
  | succ n ih =>
    intro a b he
    rw [step, step] at he
    exact previous_injective n (ih he)

theorem expired_absent (n k i : ℕ) (hn : k < n) : row n i ≠ d k := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [step]
    by_cases he : k = n
    · subst k
      intro h
      exact previous_ne n i (row_injective n h)
    · exact ih _ (by omega)

theorem diagonal_injective : Function.Injective d := by
  intro n k he
  obtain hn | rfl | hk := lt_trichotomy n k
  · exact False.elim (expired_absent k n k hn he.symm)
  · rfl
  · exact False.elim (expired_absent n k n hk he)

theorem two_at_zero (n : ℕ) : row (n+1) 0 = 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step, if_pos (show 0 < 2*(n+1) by omega)]
    simp only [Nat.zero_mod, if_true, Nat.zero_div]
    exact ih

theorem diagonal_ne_two (n : ℕ) : d n ≠ 2 := by
  cases n with
  | zero => decide
  | succ n =>
    intro he
    have h := row_injective (n+1) (he.trans (two_at_zero n).symm)
    omega

theorem tail (n i : ℕ) (hi : 2*n ≤ i) : row n i = i+n+1 := by
  induction n generalizing i with
  | zero => simp [row]
  | succ n ih =>
    rw [step, if_neg (show ¬ i < 2*n by omega)]
    rw [ih (i+1) (by omega)]
    omega

theorem from_left {n p : ℕ} (hp : p < n) : row (n+1) (2*p) = row n p := by
  rw [step, if_pos (show 2*p < 2*n by omega),
    if_pos (show (2*p)%2 = 0 by omega), show (2*p)/2 = p by omega]

theorem from_right {n p : ℕ} (hp : n < p) (hm : p ≤ 2*n) :
    row (n+1) (2*(p-n)-1) = row n p := by
  rw [step, if_pos (show 2*(p-n)-1 < 2*n by omega),
    if_neg (show ¬ (2*(p-n)-1)%2 = 0 by omega),
    show n+1+(2*(p-n)-1)/2 = p by omega]

theorem birth (n δ : ℕ) (hn : 1 ≤ n) (hd : δ ≤ 2) :
    row n (2*n-δ) = 3*n+1-δ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  rw [step, if_neg (show ¬ (2*(k+1)-δ) < 2*k by omega)]
  rw [tail k _ (by omega)]
  omega

private lemma pow_gap {t j : ℕ} (h : t ≤ j) : 2^t+(j-t) ≤ 2^j := by
  induction j with
  | zero =>
    have ht : t = 0 := by omega
    simp [ht]
  | succ j ih =>
    by_cases he : t = j+1
    · simp [he]
    have hprev := ih (by omega)
    have hpos : 0 < (2 : ℕ)^j := by positivity
    rw [pow_succ]
    omega

/-- A block of left moves reaches the diagonal when its doubled column
equals the advanced row. The initial column is at least two. -/
private theorem left_hit (N u l : ℕ) (hu : 2 ≤ u) (he : u*2^l = N+l) :
    d (N+l) = row N u := by
  have gap (s : ℕ) (hs : s ≤ l) : u*2^s+u*(l-s) ≤ u*2^l := by
    simpa [Nat.mul_add] using Nat.mul_le_mul_left u (pow_gap hs)
  have track (s : ℕ) (hs : s ≤ l) : row (N+s) (u*2^s) = row N u := by
    induction s with
    | zero => simp
    | succ s ih =>
      have hsl : s < l := by omega
      have hsmall : u*2^s < N+s := by
        have hh := gap s (by omega)
        have h := Nat.mul_le_mul_right (l-s) hu
        omega
      rw [show N+(s+1)=N+s+1 by omega, pow_succ, ← Nat.mul_assoc,
        Nat.mul_comm (u*2^s) 2, from_left hsmall]
      exact ih (by omega)
  simpa [d,he] using track l le_rfl

/-- Starting with right-edge defect D, r right moves reach the explicit
column u if the equation holds and the last column is positive. -/
private theorem right_run (n δ r u : ℕ) (hn : 1 ≤ n) (hd : δ ≤ 2) (hu : 1 ≤ u)
    (he : (δ+3)*2^r + u = 2*(n+r)+3) :
    row (n+r) u = 3*n+1-δ := by
  let D := δ+3
  let col (s : ℕ) := 2*(n+s)+3-D*2^s
  have scale (s : ℕ) (hs : s ≤ r) : D*2^s + 3*(r-s) ≤ D*2^r := by
    have hD : 3 ≤ D := by dsimp [D]; omega
    calc
      _ ≤ D*2^s+D*(r-s) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hD) _
      _ = D*(2^s+(r-s)) := (Nat.mul_add ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (pow_gap hs)
  change D*2^r + u = _ at he
  have track (s : ℕ) (hs : s ≤ r) : row (n+s) (col s) = 3*n+1-δ := by
    induction s with
    | zero =>
      simpa [col,D] using birth n δ hn hd
    | succ s ih =>
      have sub := scale (s+1) hs
      rw [pow_succ, ← Nat.mul_assoc] at sub
      have lower : n+s < col s := by dsimp [col]; omega
      have top : col s ≤ 2*(n+s) := by
        have hp : 1 ≤ (2:ℕ)^s := Nat.succ_le_of_lt (by positivity)
        have hd' : 3 ≤ D := by dsimp [D]; omega
        have hh := Nat.le_mul_of_pos_right D hp
        dsimp [col]; omega
      have next : col (s+1) = 2*(col s-(n+s))-1 := by
        dsimp [col]; rw [pow_succ, ← Nat.mul_assoc]; omega
      rw [show n+(s+1) = n+s+1 by omega,next,from_right lower top]
      exact ih (by omega)
  have final : col r = u := by dsimp [col]; omega
  simpa only [final] using track r le_rfl

private theorem modular_hit (n k : ℕ) (hk : k ≤ 2*n)
    (hit : ∃ t : ℕ, Nat.rec k (fun j p => (2*p) % (2*(n+j)+1)) t = n+t) :
    ∃ s, d s = row n k := by
  by_contra! absent
  let p (i : ℕ) := Nat.rec (motive := fun _ => ℕ) k (fun j v => (2*v) % (2*(n+j)+1)) i
  have track (i : ℕ) : row (n+i) (p i) = row n k ∧ p i ≤ 2*(n+i) := by
    induction i with
    | zero => simpa [p] using hk
    | succ i ih =>
      obtain ⟨same,top⟩ := ih
      have ne : p i ≠ n+i := fun e => absent (n+i) (by simpa only [e,d] using same)
      have pos : 0 < 2*(n+i)+1 := by omega
      have hnext : p (i+1) = (2*p i) % (2*(n+i)+1) := rfl
      have bound := Nat.mod_lt (2*p i) pos
      refine ⟨?_,by rw [hnext]; omega⟩
      rw [show n+(i+1)=n+i+1 by omega,hnext]
      rcases lt_or_ge (p i) (n+i) with h|h
      · rw [Nat.mod_eq_of_lt (by omega),from_left h]; exact same
      · have d1 : 2*p i = (2*(p i-(n+i))-1) + (2*(n+i)+1) := by omega
        rw [d1,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega),from_right (by omega) top]
        exact same
  obtain ⟨t,ht⟩ := hit
  change p t = n+t at ht
  exact absent (n+t) (by simpa only [d,ht] using (track t).1)


private theorem mersenne_pow (w r : ℕ) :
    2^r ≡ 2^(r%w) [MOD 2^w-1] := by
  let M := 2^w-1
  have hm : M+1 = 2^w := Nat.sub_add_cancel (Nat.one_le_two_pow)
  have base : 2^w ≡ 1 [MOD M] := by
    calc
      2^w = M*1+1 := by simpa using hm.symm
      _ ≡ 1 [MOD M] := Nat.ModEq.modulus_mul_add
  have eq : r = r%w + w*(r/w) := (Nat.mod_add_div r w).symm
  calc
    2^r = 2^(r%w) * (2^w)^(r/w) := by nth_rw 1 [eq]; rw [pow_add,pow_mul]
    _ ≡ 2^(r%w) * 1^(r/w) [MOD M] := (base.pow _).mul_left _
    _ = _ := by simp

private theorem log_bound (a : ℕ) : 2*(a+4) ≤ 2^(a+3) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [show a+1+3=(a+3)+1 by omega,pow_succ]
    omega

/-- The two-run equations from a new entry are impossible for four or
more terminal left steps. This bounds the search independently of the row. -/
theorem terminal_left_bound {d r l u N : ℕ} (hd : 3 ≤ d ∧ d ≤ 5)
    (hr : d*2^r+u = 2*N+3) (hl : u*2^l = N+l) : l ≤ 3 := by
  by_contra! too
  obtain ⟨a,rfl⟩ : ∃ a, l=a+4 := ⟨l-4,by omega⟩
  let w := a+5
  let v := 2^(a+3)
  let M := 2^w-1
  let i := r%w
  have vv := log_bound a
  change 2*(a+4) ≤ v at vv
  have pw : 2^w = 4*v := by dsimp [w,v]; ring
  have MM : M+1 = 4*v := by dsimp [M]; rw [pw]; omega
  have whole : d*2^r+2*(a+4) = M*u+3 := by
    have scale := congrArg (·*u) MM
    have pow : 2^(a+4) = 2*v := by dsimp [v]; ring
    rw [pow] at hl
    nlinarith
  have shift := (mersenne_pow w r).mul_left d
  have m : d*2^i + (2*(a+4)-3) ≡ 0 [MOD M] := by
    have e : d*2^r + (2*(a+4)-3) = M*u := by omega
    exact ((shift.symm).add_right _).trans (by rw [e]; simp [Nat.ModEq,M])
  obtain ⟨b,hb⟩ := Nat.modEq_zero_iff_dvd.mp m
  have ii : i ≤ a+4 := by have := Nat.mod_lt r (by dsimp [w]; omega : 0 < w); dsimp [i,w] at *; omega
  have pmax : 2^i ≤ 2*v := by
    calc
      _ ≤ (2:ℕ)^(a+4) := Nat.pow_le_pow_right (by decide) ii
      _ = 2*v := by dsimp [v]; ring
  have valmax : d*2^i ≤ 5*(2*v) := Nat.mul_le_mul hd.2 pmax
  have small : b ≤ 2 := by
    by_contra! g
    have := Nat.mul_le_mul_left M g
    omega
  have big : b ≥ 1 := by
    by_contra! g
    have : b=0 := by omega
    simp_all
  have imin : a+3 ≤ i := by
    by_contra! g
    have pi : 2^i ≤ 2^(a+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have p4 : 2^(a+2)*2=v := by dsimp [v]; ring
    have upper := Nat.mul_le_mul hd.2 pi
    have lower := Nat.mul_le_mul_left M big
    omega
  have div1 : v ∣ d*2^i := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 imin) d
  have div2 : v ∣ (M+1)*b := by rw [MM]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have eq : (d*2^i)+(2*(a+4)-3+b) = (M+1)*b := by rw [Nat.add_mul]; simp; omega
  rw [← eq] at div2
  have factor := (Nat.dvd_add_right div1).mp div2
  have le := Nat.le_of_dvd (by omega : 0 < 2*(a+4)-3+b) factor
  omega

/-- Exact residue restrictions for the initial right run followed by a left run. -/
theorem run_lengths {D r l u N : ℕ} (hD : 3 ≤ D ∧ D ≤ 5)
    (hr : D*2^r+u = 2*N+3) (hl : u*2^l = N+l) :
    l = 0 ∨ (l=1 ∧ D=4 ∧ r%2=0) ∨ (l=1 ∧ D=5 ∧ r%2=1) ∨
    (l=2 ∧ D=3 ∧ r%3=1) ∨ (l=2 ∧ D=5 ∧ r%3=2) ∨ (l=3 ∧ D=3 ∧ r%4=2) := by
  have size := terminal_left_bound hD hr hl
  let M := 2^(l+1)-1
  have mm : M+1=2^(l+1) := Nat.sub_add_cancel Nat.one_le_two_pow
  have whole : D*2^r + 2*l = M*u+3 := by
    have scale := congrArg (·*u) mm
    rw [pow_succ] at scale
    nlinarith
  have cong : D*2^(r%(l+1)) + 2*l ≡ 3 [MOD M] :=
    (((mersenne_pow (l+1) r).symm.mul_left D).add_right _).trans
      (by rw [whole]; exact Nat.ModEq.modulus_mul_add)
  let i := r%(l+1)
  have i_lt : i < l+1 := Nat.mod_lt _ (by omega)
  have finite_check : ∀ (d : Fin 6) (s j : Fin 4), 3 ≤ d.val → j.val < s.val+1 →
      (d.val*2^j.val+2*s.val)%(2^(s.val+1)-1) = 3%(2^(s.val+1)-1) →
      s.val=0 ∨ (s.val=1 ∧ d.val=4 ∧ j.val=0) ∨ (s.val=1 ∧ d.val=5 ∧ j.val=1) ∨
      (s.val=2 ∧ d.val=3 ∧ j.val=1) ∨ (s.val=2 ∧ d.val=5 ∧ j.val=2) ∨
      (s.val=3 ∧ d.val=3 ∧ j.val=2) := by decide +kernel
  have cases := finite_check ⟨D,by omega⟩ ⟨l,by omega⟩ ⟨i,by omega⟩ hD.1 i_lt cong
  dsimp only at cases
  dsimp only [i] at cases
  rcases cases with e|⟨e,h,j⟩|⟨e,h,j⟩|⟨e,h,j⟩|⟨e,h,j⟩|⟨e,h,j⟩ <;> simp_all


/-- The outermost entry follows modular doubling. Only births outside the
explicit pairs of consecutive right and left runs still need a hitting time. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  (∀ r l u : ℕ, 2 ≤ u → 3*2^r + u = 2*(n+r)+3 → u*2^l ≠ n+r+l) →
  ∃ t : ℕ, Nat.rec (2*n) (fun j p => (2*p) % (2*(n+j)+1)) t = n+t

/-- The middle entry follows modular doubling. Only births outside the
explicit pairs of consecutive right and left runs still need a hitting time. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
  (∀ r l u : ℕ, 2 ≤ u → 4*2^r + u = 2*(n+r)+3 → u*2^l ≠ n+r+l) →
  ∃ t : ℕ, Nat.rec (2*n-1) (fun j p => (2*p) % (2*(n+j)+1)) t = n+t

/-- The innermost entry follows modular doubling. Only births outside the
explicit pairs of consecutive right and left runs still need a hitting time. -/
def H3 : Prop := ∀ n : ℕ, 2 ≤ n →
  (∀ r l u : ℕ, 2 ≤ u → 5*2^r + u = 2*(n+r)+3 → u*2^l ≠ n+r+l) →
  ∃ t : ℕ, Nat.rec (2*n-2) (fun j p => (2*p) % (2*(n+j)+1)) t = n+t

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a356379.main := by
  intro h0 h1 h2
  refine ⟨?_, diagonal_ne_two⟩
  intro m hm hm2
  have exists_hit : ∃ s, d s = m := by
    by_cases one : m = 1
    · subst m; exact ⟨0,rfl⟩
    let n := (m+1)/3
    let δ := 3*n+1-m
    have hn : 1 ≤ n := by dsimp [n]; omega
    have hd : δ ≤ 2 := by dsimp [δ,n]; omega
    have value : 3*n+1-δ = m := by dsimp [δ,n]; omega
    by_cases early : ∃ r l u : ℕ, 2 ≤ u ∧
        (l=0 ∨ (l=1 ∧ δ+3=4 ∧ r%2=0) ∨ (l=1 ∧ δ+3=5 ∧ r%2=1) ∨
         (l=2 ∧ δ+3=3 ∧ r%3=1) ∨ (l=2 ∧ δ+3=5 ∧ r%3=2) ∨
         (l=3 ∧ δ+3=3 ∧ r%4=2)) ∧
        (δ+3)*2^r+u = 2*(n+r)+3 ∧ u*2^l = n+r+l
    · obtain ⟨r,l,u,hu,_,hr,hl⟩ := early
      exact ⟨n+r+l,(left_hit (n+r) u l hu hl).trans
        ((right_run n δ r u hn hd (by omega) hr).trans value)⟩
    · have remaining (r l u : ℕ) (hu : 2 ≤ u)
          (hr : (δ+3)*2^r+u = 2*(n+r)+3) (hl : u*2^l = n+r+l) : False :=
        early ⟨r,l,u,hu,run_lengths (by omega) hr hl,hr,hl⟩
      have reaches : ∃ t : ℕ, Nat.rec (2*n-δ) (fun j p => (2*p) % (2*(n+j)+1)) t = n+t := by
        obtain e|e|e : δ=0 ∨ δ=1 ∨ δ=2 := by omega
        · simpa [e] using h0 n hn (by simpa [e] using remaining)
        · simpa [e] using h1 n hn (by simpa [e] using remaining)
        · have hn' : 2 ≤ n := by omega
          simpa [e] using h2 n hn' (by simpa [e] using remaining)
      obtain ⟨t, ht⟩ := modular_hit n (2*n-δ) (by omega) reaches
      exact ⟨t, ht.trans ((birth n δ hn hd).trans value)⟩
  obtain ⟨s,hs⟩ := exists_hit
  exact ⟨s,hs,fun j hj => diagonal_injective (hj.trans hs.symm)⟩
end OMA.R_oeis_a356379_R2

import OMAReductions.R_oeis_a046232_R1_H1_R1_H2_R2
import Mathlib

open OMA.R_oeis_a046232_R1_H1_R1_H2_R2

/-
# Incompatible quadratic palindromes

Credit: @retiredrats
Source: https://oeis.org/A046232

Let Y=4^w, A=3c, B=3(c²+Y). From their outer digits A and B
both start and end with 3. The defect 3(B+3)-6A is (A-3)²+9Y.
If 4^t exactly divides A-3, then through all positions i < min(2t,w)
the low digits of B after the units digit must double those of A
without carry. Indeed, the reflected high prefixes have nonnegative
defect, so the digit differences cannot be negative. They cannot be
as large as 4 either. At 2t the defect digit would have to be 3, which
is impossible by the size of A-3Y inferred from position t.
-/

namespace QuadMirror

def Symm (n L : ℕ) : Prop :=
  ∀ i ≤ L, n / 4^i % 4 = n / 4^(L-i) % 4

def top (n L i : ℕ) := n / 4^(L-i)
def dig (n i : ℕ) := n / 4^i % 4

lemma recur {n L i : ℕ} (pal : Symm n L) (lt : i < L) :
    top n L (i+1) = 4*top n L i + dig n (i+1) := by
  unfold top dig
  rw [pal (i+1) lt, show L-i = L-(i+1)+1 by omega,
      pow_succ,← Nat.div_div_eq_div_mul,Nat.div_add_mod]

lemma first {n L : ℕ} (cap : n < 4^(L+1)) (pal : Symm n L) :
    top n L 0 = n%4 := by
  have e := pal 0 (by omega)
  simp only [pow_zero,Nat.div_one,Nat.sub_zero] at e
  have p : n / 4^L < 4 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
    rw [mul_comm,← pow_succ];exact cap)
  unfold top
  rw [Nat.sub_zero,e,Nat.mod_eq_of_lt p]

lemma empty {n L d i : ℕ} (cap : n < 4^(L+1)) (pal : Symm n L)
    (hd : d < 4) (le : i ≤ L) (lo : n%4^(i+1) = d) :
    top n L i = 4^i*d := by
  induction i with
  | zero =>
    rw [first cap pal,pow_zero,one_mul]
    simpa using lo
  | succ i ih =>
    have prev : n%4^(i+1) = d := by
      rw [← Nat.mod_mod_of_dvd n (pow_dvd_pow 4 (Nat.le_succ (i+1))),lo]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le hd (Nat.le_self_pow (by omega) _))
    have next : dig n (i+1) = 0 := by
      unfold dig
      rw [← Nat.mod_mul_right_div_self,← pow_succ,lo]
      exact Nat.div_eq_of_lt (lt_of_lt_of_le hd (Nat.le_self_pow (by omega) _))
    rw [recur pal le,ih (by omega) prev,next,pow_succ'];ring

lemma upper (n d : ℕ) (p : 0 < d) : n < (n/d+1)*d :=
  (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)

lemma leading {w c : ℕ} (nc : ¬ 4 ∣ c) (a : 3*c < 4*4^w)
    (pa : Symm (3*c) w) (pb : Symm (3*(c^2+4^w)) (2*w)) (b : 3*(c^2+4^w) < 4*(4^w)^2) :
    0 < w ∧ 3*c%4 = 3 ∧ 3*(c^2+4^w)%4 = 3 ∧ 3*4^w ≤ 3*c := by
  have hw : 0 < w := by
    by_contra! h
    rw [show w=0 by omega,pow_zero] at b
    nlinarith [show 1 ≤ c by omega]
  have y : 4 ≤ 4^w := Nat.le_self_pow hw.ne' _
  have m : 4^w%4=0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ hw.ne')
  have a0 := first (show 3*c < 4^(w+1) by rw [pow_succ'];exact a) pa
  have b0 := first (show 3*(c^2+4^w) < 4^(2*w+1) by
    rw [pow_succ' (4:ℕ),mul_comm 2 w,pow_mul];exact b) pb
  unfold top at a0 b0
  rw [Nat.sub_zero] at a0
  rw [Nat.sub_zero,mul_comm 2 w,pow_mul] at b0
  have lowa := Nat.div_mul_le_self (3*c) (4^w)
  have higha := upper (3*c) (4^w) (by positivity)
  have lowb := Nat.div_mul_le_self (3*(c^2+4^w)) ((4^w)^2)
  have highb := upper (3*(c^2+4^w)) ((4^w)^2) (by positivity)
  rw [a0] at lowa higha
  rw [b0] at lowb highb
  have split : c%4=1 ∨ c%4=2 ∨ c%4=3 := by omega
  have tmp : 3*(c^2+4^w)%4 = 3*((c%4)^2%4 + 4^w%4)%4 := by
    rw [Nat.mul_mod 3 (c^2+4^w),Nat.add_mod,Nat.pow_mod]
    simp only [show 3%4=3 by decide,Nat.mul_mod_mod]
  rcases split with e|e|e
  · rw [e,m] at tmp
    norm_num at tmp
    have u : 3*c%4=3 := by omega
    rw [u] at lowa
    exact ⟨hw,u,tmp,lowa⟩
  · rw [e,m] at tmp
    norm_num at tmp
    have u : 3*c%4=2 := by omega
    rw [u] at lowa
    rw [tmp] at highb
    nlinarith [Nat.pow_le_pow_left lowa 2]
  · rw [e,m] at tmp
    norm_num at tmp
    have u : 3*c%4=1 := by omega
    rw [u] at higha
    rw [tmp] at lowb
    nlinarith [Nat.pow_lt_pow_left higha (by decide : 2 ≠ 0)]

lemma splitAt {w i : ℕ} (le : i ≤ w) :
    4^w = 4^i*4^(w-i) ∧ 4^(2*w-i) = 4^(w-i)*4^w := by
  constructor
  · rw [← pow_add,Nat.add_sub_of_le le]
  · rw [← pow_add,show w-i+w=2*w-i by omega]

lemma defect {A B w : ℕ} (ha : 3*4^w ≤ A) (eq : 3*B = A^2+9*4^w) (i : ℕ) (le : i ≤ w) :
    2 * top A w i ≤ top B (2*w) i + 3*4^i := by
  obtain ⟨u,v⟩ := splitAt le
  have low := Nat.div_mul_le_self A (4^(w-i))
  have high := upper B (4^(2*w-i)) (by positivity)
  have bound : 2*A*4^w ≤ B+3*(4^w)^2 := by
    rw [← Nat.add_sub_of_le ha] at eq ⊢
    nlinarith only [eq,Nat.zero_le ((A-3*4^w)^2),Nat.zero_le (4^w)]
  rw [v] at high
  unfold top
  rw [v]
  apply Nat.le_of_lt_succ
  apply (Nat.mul_lt_mul_right (show 0 < 4^(w-i)*4^w by positivity)).mp
  nlinarith only [high,bound,Nat.mul_le_mul_right (4^w) low,
    congrArg (fun x => x*4^w) u]

lemma digit_rules {A B i q : ℕ} (low : B%4^i+3=2*(A%4^i))
    (eq : 3*(B+3) = 6*A+4^i*q) :
    (q%4=0 → dig B i = 2*dig A i ∨ dig B i < 2*dig A i) ∧
    (q%4=1 → 2*dig A i ≤ dig B i → dig B i = 2*dig A i + 3) := by
  have rel : 3*(B/4^i) = 6*(A/4^i)+q := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4^i by positivity)
    nlinarith only [low,eq,Nat.div_add_mod A (4^i),Nat.div_add_mod B (4^i)]
  unfold dig
  omega


lemma compareDigits {A B w j : ℕ} (ha : 3*4^w ≤ A) (eq : 3*B = A^2+9*4^w)
    (pa : Symm A w) (pb : Symm B (2*w)) (lt : j < w)
    (h : top B (2*w) j + 3*4^j = 2*top A w j) :
    2*dig A (j+1) ≤ dig B (j+1) := by
  have z := defect ha eq (j+1) lt
  rw [recur pa lt,recur pb (by omega),pow_succ] at z
  omega

lemma simultaneous {A B w t z : ℕ}
    (ha : 3*4^w ≤ A) (eq : 3*B = A^2+9*4^w)
    (pa : Symm A w) (pb : Symm B (2*w)) (upperA : A < 4*4^w)
    (upperB : B < 4*(4^w)^2) (a0 : A%4=3) (b0 : B%4=3)
    (d : 3*(B+3)=6*A+4^(2*t)*z^2+9*4^w)
    (i : ℕ) (iw : i < w) (it : i < 2*t) :
    top B (2*w) i + 3*4^i = 2*top A w i ∧ B%4^(i+1)+3=2*(A%4^(i+1)) := by
  induction i with
  | zero =>
    have x : A < 4^(w+1) := by rw [pow_succ'];exact upperA
    have y : B < 4^(2*w+1) := by rw [pow_succ',mul_comm 2 w,pow_mul];exact upperB
    rw [first x pa,first y pb,pow_zero,show 4^(0+1) = 4 by decide,a0,b0]
    decide
  | succ j ih =>
    obtain ⟨high,low⟩ := ih (by omega) (by omega)
    have le := compareDigits ha eq pa pb (by omega) high
    obtain ⟨u,hu⟩ := pow_dvd_pow (4:ℕ) (show j+1+1 ≤ 2*t by omega)
    obtain ⟨v,hv⟩ := pow_dvd_pow (4:ℕ) (show j+1+1 ≤ w by omega)
    have h : 3*(B+3) = 6*A + 4^(j+1)*(4*(u*z^2+9*v)) := by
      rw [d,hu,hv,pow_succ 4 (j+1)]
      ring
    have next : dig B (j+1)=2*dig A (j+1) :=
      ((digit_rules low h).1 (Nat.mul_mod_right _ _)).resolve_right (Nat.not_lt_of_le le)
    constructor
    · rw [recur pa (by omega),recur pb (by omega),next,pow_succ]
      omega
    · rw [pow_succ 4 (j+1),Nat.mod_mul,Nat.mod_mul (x:=A)]
      unfold dig at next
      nlinarith only [low,congrArg (fun m => 4^(j+1)*m) next]

lemma beforeMiddle {A B w t : ℕ} (hw : 0 < w) (ha : 3*4^w ≤ A)
    (eq : 3*B = A^2+9*4^w) (pa : Symm A w) (pb : Symm B (2*w)) (a0 : A%4=3)
    (align : ∀ i < w, i < 2*t →
      top B (2*w) i + 3*4^i = 2*top A w i ∧ B%4^(i+1)+3=2*(A%4^(i+1))) :
    2*t < w := by
  by_contra! bad
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  have le := compareDigits ha eq pa pb (Nat.lt_succ_self j)
    (align j (by omega) (by omega)).1
  have a : dig A (j+1) = 3 := by
    have x := pa 0 (by omega)
    simp only [pow_zero,Nat.div_one,Nat.sub_zero] at x
    exact x.symm.trans a0
  rw [a] at le
  exact (Nat.not_lt_of_le le) (lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 4)) (by decide))

lemma deviation {A B w t z : ℕ} (ht : 0 < t) (hw : 2*t < w) (nz : ¬ 4 ∣ z)
    (eq : 3*B = A^2+9*4^w) (pa : Symm A w) (pb : Symm B (2*w))
    (ha : 3*4^w ≤ A) (small : A < 4*4^w) (form : A = 3+4^t*z)
    (align : ∀ i < w, i < 2*t →
      top B (2*w) i + 3*4^i = 2*top A w i ∧ B%4^(i+1)+3=2*(A%4^(i+1))) :
    z%4 = 1 ∧ 4*(A-3*4^w)^2 < 9*4^(w-2*t)*4^w := by
  have p : 3 < 4^t := lt_of_lt_of_le (by decide : 3 < 4) (Nat.le_self_pow ht.ne' _)
  have r := (Nat.div_mod_unique (show 0 < 4^t by omega)).mpr ⟨form.symm,p⟩
  have fe : dig A t = z%4 := by unfold dig;rw [r.1]
  have bound : 2 * dig A t ≤ dig B t := by
    have m := compareDigits ha eq pa pb (show t-1 < w by omega)
      (align (t-1) (by omega) (by omega)).1
    rwa [Nat.sub_add_cancel ht] at m
  have low : z%4=1 := by
    have b : dig B t < 4 := Nat.mod_lt _ (by decide)
    omega
  refine ⟨low,?_⟩
  have u : top A w t = 3*4^t+1 := by
    have recu := recur pa (show t-1 < w by omega)
    rw [Nat.sub_add_cancel ht] at recu
    have e0 : A % 4^(t-1+1) = 3 := by rw [Nat.sub_add_cancel ht];exact r.2
    rw [recu,empty (by rw [pow_succ'];exact small) pa (by decide : 3<4) (by omega) e0,fe,low]
    have v : 4^t = 4*4^(t-1) := by rw [← pow_succ',Nat.sub_add_cancel ht]
    omega
  have v := (align t (by omega) (by omega)).1
  rw [u] at v
  have q : top B (2*w) t = 3*4^t+2 := by omega
  have h := upper B (4^(2*w-t)) (by positivity)
  unfold top at q
  rw [q,(splitAt (show t ≤ w by omega)).2] at h
  have f : B < 3*(4^w)^2+3*4^(w-t)*4^w := by
    nlinarith only [h,congrArg (fun n => n*4^w) (splitAt (show t ≤ w by omega)).1]
  have diff : 3*4^w+(A-3*4^w) = A := Nat.add_sub_of_le ha
  have inequality : 2*(A-3*4^w) < 3*4^(w-t) := by
    apply (Nat.mul_lt_mul_right (show 0 < 4^w by positivity)).mp
    rw [← diff] at eq
    nlinarith
  have hsq : (4^(w-t))^2 = 4^(w-2*t)*4^w := by
    rw [← pow_mul,← pow_add,show (w-t)*2=w-2*t+w by omega]
  nlinarith only [Nat.pow_lt_pow_left inequality (by decide : 2 ≠ 0),hsq]

lemma impossible {A B w i : ℕ} (ha : 3*4^w ≤ A) (eq : 3*B = A^2+9*4^w)
    (lt : i < w) (tiny : 4*(A-3*4^w)^2 < 9*4^(w-i)*4^w)
    (bad : top B (2*w) i+3*4^i=2*top A w i+3) : False := by
  have h := upper A (4^(w-i)) (by positivity)
  have v := Nat.div_mul_le_self B (4^(2*w-i))
  obtain ⟨yu,bu⟩ := splitAt lt.le
  unfold top at bad
  rw [bu] at bad v
  have a : (A+1)*4^w ≤ (A/4^(w-i)+1)*4^(w-i)*4^w := Nat.mul_le_mul_right _ h
  have p : 4 ≤ 4^(w-i) := Nat.le_self_pow (by omega) _
  have sq : 3*B+9*(4^w)^2 = 6*A*4^w+(A-3*4^w)^2+9*4^w := by
    rw [eq]
    have d := Nat.add_sub_of_le ha
    nlinarith only [congrArg (fun m => m^2) d,congrArg (fun m => m*4^w) d]
  nlinarith only [v,a,sq,tiny,congrArg (fun m => m*4^(w-i)*4^w) bad,
    congrArg (fun m => m*4^w) yu,Nat.mul_le_mul_right (4^w) p]

lemma lastStep {A B w t z : ℕ} (ht : 0 < t) (hw : 2*t < w)
    (pa : Symm A w) (pb : Symm B (2*w))
    (ha : 3*4^w ≤ A) (eq : 3*B = A^2+9*4^w)
    (d : 3*(B+3)=6*A+4^(2*t)*z^2+9*4^w) (hz : z%4 = 1)
    (prev : top B (2*w) (2*t-1) + 3*4^(2*t-1) = 2*top A w (2*t-1) ∧
      B%4^(2*t)+3=2*(A%4^(2*t))) :
    top B (2*w) (2*t)+3*4^(2*t)=2*top A w (2*t)+3 := by
  have e : 3*(B+3) = 6*A + 4^(2*t)*(z^2+9*4^(w-2*t)) := by
    rw [d]
    nlinarith only [(splitAt hw.le).1]
  have hm : (z^2+9*4^(w-2*t))%4 = 1 := by
    have f : 4 ∣ 4^(w-2*t) := dvd_pow_self 4 (by omega)
    have v : z^2%4 = 1 := by rw [Nat.pow_mod,hz]
    rw [Nat.add_mod,v,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right f 9)]
  have a : 2*t-1+1=2*t := by omega
  have le := compareDigits ha eq pa pb (show 2*t-1<w by omega) prev.1
  rw [a] at le
  have full := (digit_rules prev.2 e).2 hm le
  have v := recur pa (show 2*t-1<w by omega)
  have u := recur pb (show 2*t-1<2*w by omega)
  have y := pow_succ (4:ℕ) (2*t-1)
  rw [a] at v u y
  rw [v,u,y,full]
  have h := prev.1
  omega

lemma contradiction {A B w : ℕ} (hw : 0 < w)
    (ha : 3*4^w ≤ A) (eq : 3*B = A^2+9*4^w)
    (pa : Symm A w) (pb : Symm B (2*w)) (upperA : A < 4*4^w)
    (upperB : B < 4*(4^w)^2) (a0 : A%4=3) (b0 : B%4=3) : False := by
  have y : 4 ≤ 4^w := Nat.le_self_pow hw.ne' _
  obtain ⟨t,z,nz,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show A-3≠0 by omega) 4 (by decide)
  have form : A = 3+4^t*z := by omega
  have ht : 0 < t := by
    by_contra! h
    rw [show t=0 by omega,pow_zero,one_mul] at form
    omega
  have d : 3*(B+3)=6*A+4^(2*t)*z^2+9*4^w := by
    rw [form] at eq ⊢
    rw [mul_comm 2 t,pow_mul]
    nlinarith only [eq]
  have align := simultaneous ha eq pa pb upperA upperB a0 b0 d
  have tw := beforeMiddle hw ha eq pa pb a0 align
  obtain ⟨hz,small⟩ := deviation ht tw nz eq pa pb ha upperA form align
  have prev := align (2*t-1) (by omega) (by omega)
  rw [show 2*t-1+1=2*t by omega] at prev
  exact impossible ha eq tw small (lastStep ht tw pa pb ha eq d hz prev)

end QuadMirror

theorem OMA.solution : OMA.R_oeis_a046232_R1_H1_R1_H2_R2.H3 := by
  intro w c nc a pa pb b
  obtain ⟨hw,u,v,low⟩ := QuadMirror.leading nc a pa pb b
  exact QuadMirror.contradiction hw low (by ring) pa pb a b u v

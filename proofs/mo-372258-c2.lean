import OMAStatements.S_mo_372258_c2

-- Touchard's recurrence. The polynomial below was found by matching
-- coefficients for the change of variables (a,b,x,y) -> (a+b,b,x,y-x).
-- The point criterion then follows as in Chris Wuthrich's comment.
namespace OMA.P_mo_372258_c2
open Finset OMA.S_mo_372258_c2

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def space (n : ℕ) : Finset Quad :=
  let s := Icc 1 n
  (s ×ˢ s ×ˢ s ×ˢ s).filter fun (a,b,x,y) => a*x+b*y = n

theorem memSpace {n a b x y : ℕ} :
    (a,b,x,y) ∈ space n ↔ 0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < y ∧ a*x+b*y = n := by
  simp only [space, mem_filter, mem_product, mem_Icc]
  refine ⟨by omega, fun ⟨ha,hb,hx,hy,e⟩ => ?_⟩
  have := Nat.le_mul_of_pos_right a hx
  have := Nat.le_mul_of_pos_left x ha
  have := Nat.le_mul_of_pos_right b hy
  have := Nat.le_mul_of_pos_left y hb
  omega

def F (a b x y : ℤ) : ℤ :=
  a^4*x^2 + b^4*y^2 - 6*a^3*b*x^2 - 6*a*b^3*y^2 -
  8*a*b*(a^2+b^2)*x*y + 6*a^2*b^2*(x^2+3*x*y+y^2)

def value (q : Quad) : ℤ := F q.1 q.2.1 q.2.2.1 q.2.2.2

def target (n : ℕ) (q : Quad) : ℤ :=
  6 * (q.1 : ℤ) * q.2.1 * (3*(n : ℤ)^2 - 5*((q.1 : ℤ)*q.2.2.1)^2 -
    5*((q.2.1 : ℤ)*q.2.2.2)^2)

theorem diff (a b x y : ℤ) :
    6*a*b*(3*(a*x+b*y)^2-5*(a*x)^2-5*(b*y)^2) = F a b x y - F (a+b) b x (y-x) := by
  unfold F
  ring

def flipQ (q : Quad) : Quad := (q.2.1,q.1,q.2.2.2,q.2.2.1)

def swapQ (q : Quad) : Quad := (q.2.2.1,q.2.2.2,q.1,q.2.1)

theorem invSum (n : ℕ) (g : Quad → Quad) (h : ∀ q ∈ space n, g q ∈ space n)
    (hg : ∀ q, g (g q) = q) (f : Quad → ℤ) : ∑ q ∈ space n, f (g q) = ∑ q ∈ space n, f q :=
  sum_nbij' g g h h (fun q _ => hg q) (fun q _ => hg q) fun _ _ => rfl

theorem flipSum (n : ℕ) (f : Quad → ℤ) : ∑ q ∈ space n, f (flipQ q) = ∑ q ∈ space n, f q :=
  invSum n flipQ (fun (a,b,x,y) h => by simp only [flipQ, memSpace] at h ⊢; omega) (fun _ => rfl) f

def correction (q : Quad) : ℤ :=
  if q.2.2.1 < q.2.2.2 then
    F (q.1 + (q.2.1 : ℤ)) q.2.1 q.2.2.1 ((q.2.2.2 : ℤ)-q.2.2.1)
  else 0

def edge (q : Quad) : ℤ :=
  if q.2.2.1 = q.2.2.2 then F (q.1 + (q.2.1 : ℤ)) q.2.1 q.2.2.1 0 else 0

def side (q : Quad) : ℤ := if q.2.1 < q.1 then value q else 0

def diag (q : Quad) : ℤ := if q.1 = q.2.1 then value q else 0

theorem shear (n : ℕ) :
    ∑ q ∈ space n, correction q = ∑ q ∈ space n, side q := by
  unfold correction side
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun (a,b,x,y) => (a+b,b,x,y-x)) (fun (a,b,x,y) => (a-b,b,x,y+x)) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨a,b,x,y⟩ h
    simp only [mem_filter, memSpace] at h ⊢
    have := h.2.le
  · have := Nat.mul_le_mul_left b this
    simp only [add_mul, Nat.mul_sub]
    omega
  · have := Nat.mul_le_mul_right x this
    simp only [Nat.sub_mul, mul_add]
    omega
  · simp [this]
  · simp [this]
  · simp [value, this]

theorem cancel (n : ℕ) :
    ∑ q ∈ space n, target n q = ∑ q ∈ space n, diag q - ∑ q ∈ space n, edge q := by
  have h : ∑ q ∈ space n, target n q =
      ∑ q ∈ space n, (diag q + side q + side (flipQ q) -
        (correction q + correction (flipQ q)) - edge q) := by
    refine sum_congr rfl fun (a,b,x,y) hq => ?_
    obtain ⟨-,-,-,-,rfl⟩ := memSpace.mp hq
    have s : F b a y x = F a b x y := by unfold F; ring
    have t : (if a = b then F a b x y else 0) + (if b < a then F a b x y else 0) +
        (if a < b then F a b x y else 0) = F a b x y := by split_ifs <;> omega
    simp only [target, diag, side, correction, edge, flipQ, value, s, t, Nat.cast_add, Nat.cast_mul]
    rcases lt_trichotomy x y with h | rfl | h
    · simp [h, h.not_gt, h.ne, diff]
    · simp [diff]
    · simp [h, h.not_gt, h.ne']
      linear_combination diff b a y x + s
  rw [h]
  simp only [sum_sub_distrib, sum_add_distrib]
  rw [flipSum n side, flipSum n correction, shear]
  ring

theorem diagSum (n : ℕ) (hn : 0 < n) (f : Quad → ℤ) :
    ∑ q ∈ space n, (if q.1 = q.2.1 then f q else 0) =
      ∑ d ∈ n.divisors, ∑ i ∈ Ico 1 (n/d), f (d,d,i,n/d-i) := by
  rw [← sum_filter, sum_sigma']
  refine Eq.symm (sum_nbij' (fun p => (p.1,p.1,p.2,n/p.1-p.2)) (fun q => ⟨q.1,q.2.2.1⟩) ?_ ?_
    (fun _ _ => rfl) ?_ fun _ _ => rfl)
  · rintro ⟨d,i⟩ h
    simp only [mem_sigma, mem_Ico] at h
    have := Nat.pos_of_mem_divisors h.1
    refine mem_filter.mpr ⟨memSpace.mpr ⟨this,this,h.2.1,by dsimp; omega,?_⟩,rfl⟩
    rw [← mul_add, Nat.add_sub_of_le h.2.2.le, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h.1)]
  all_goals
    rintro ⟨a,b,x,y⟩ h
    simp only [mem_filter, memSpace] at h
    obtain ⟨⟨ha,-,hx,hy,e⟩,rfl⟩ := h
    have k : n/a = x+y := by rw [← e, ← mul_add, Nat.mul_div_cancel_left _ ha]
  · exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨⟨x+y, by rw [mul_add, e]⟩, hn.ne'⟩,
      mem_Ico.mpr (by dsimp; omega)⟩
  · simp [k]

theorem moments (d : ℤ) (m : ℕ) (hm : 0 < m) :
    ∑ i ∈ Ico 1 m, (d^2 - (m:ℤ)^2 + 6*m*i - 6*(i:ℤ)^2) = ((m:ℤ)-1)*(d^2+m) := by
  have h (k : ℕ) : ∑ i ∈ range k, (d^2 - (m:ℤ)^2 + 6*m*i - 6*(i:ℤ)^2) =
      k*(d^2 - m^2) + 3*m*k*(k-1) - k*(k-1)*(2*k-1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [sum_Ico_eq_sub _ hm, h, sum_range_one]
  push_cast
  ring

theorem boundary (n : ℕ) (hn : 0 < n) :
    ∑ q ∈ space n, target n q = (n : ℤ)^2 * ((n : ℤ)-1) * sig n := by
  have h : ∀ d ∈ n.divisors, ∑ i ∈ Ico 1 (n/d), value (d,d,i,n/d-i) -
      ∑ i ∈ Ico 1 (n/d), F (i + ((n/d-i : ℕ) : ℤ)) (n/d-i : ℕ) d 0 =
      (n:ℤ)^2 * (n*d - d^2) + (n:ℤ)^2 * (((n/d : ℕ) : ℤ)^2 - (n/d : ℕ)) := fun d hd => by
    have e : (d:ℤ) * (n/d : ℕ) = n := mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have m := moments d (n/d) (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd))
    have t : ∀ i ∈ Ico 1 (n/d), value (d,d,i,n/d-i) - F (i + ((n/d-i : ℕ) : ℤ)) (n/d-i : ℕ) d 0 =
        (n:ℤ)^2 * (d^2 - ((n/d : ℕ):ℤ)^2 + 6*(n/d : ℕ)*i - 6*(i:ℤ)^2) := fun i hi => by
      rw [← e]
      simp only [value, F, Nat.cast_sub (mem_Ico.mp hi).2.le]
      ring
    rw [← sum_sub_distrib, sum_congr rfl t, ← mul_sum, m]
    linear_combination (n:ℤ)^2 * d * e
  rw [cancel, ← invSum n swapQ (fun (a,b,x,y) h => by
    simp only [swapQ, memSpace, mul_comm] at h ⊢; omega) (fun _ => rfl) edge]
  dsimp only [diag, edge, swapQ]
  rw [diagSum n hn, diagSum n hn, ← sum_sub_distrib, sum_congr rfl h, sum_add_distrib,
    Nat.sum_div_divisors n fun m => (n:ℤ)^2 * ((m:ℤ)^2 - m), ← sum_add_distrib, sig, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def w (n : ℕ) (q : Quad) : ℤ :=
  (3*(n : ℤ)^2 - 10*((q.1 : ℤ)*q.2.2.1)^2) * q.1 * q.2.1

theorem expand (n : ℕ) :
    ∑ q ∈ space n, w n q =
      ∑ k ∈ Ico 1 n, (3*(n : ℤ)^2-10*(k : ℤ)^2)*sig k*sig (n-k) := by
  simp only [sig, mul_sum, sum_mul, ← sum_product_right']
  rw [sum_sigma']
  refine sum_nbij' (fun q => ⟨q.1*q.2.2.1,q.1,q.2.1⟩)
    (fun p => (p.2.1,p.2.2,p.1/p.2.1,(n-p.1)/p.2.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b,x,y⟩ h
    obtain ⟨ha,hb,hx,hy,rfl⟩ := memSpace.mp h
    have := Nat.mul_pos ha hx
    have := Nat.mul_pos hb hy
    simp [*]
    omega
  · rintro ⟨k,a,b⟩ h
    simp only [mem_sigma, mem_Ico, mem_product] at h
    obtain ⟨hk,da,db⟩ := h
    refine memSpace.mpr ⟨Nat.pos_of_mem_divisors da, Nat.pos_of_mem_divisors db,
      Nat.div_pos (Nat.divisor_le da) (Nat.pos_of_mem_divisors da),
      Nat.div_pos (Nat.divisor_le db) (Nat.pos_of_mem_divisors db), ?_⟩
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors da),
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors db)]
    omega
  · rintro ⟨a,b,x,y⟩ h
    obtain ⟨ha,hb,-,-,rfl⟩ := memSpace.mp h
    simp [ha, hb]
  · rintro ⟨k,a,b⟩ h
    simp only [mem_sigma, mem_product] at h
    simp [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h.2.1)]
  · simp [w]

theorem recurrence (n : ℕ) (hn : 0 < n) :
    (n : ℤ)^2 * ((n : ℤ)-1) * sig n =
      6 * ∑ k ∈ Ico 1 n, (3*(n : ℤ)^2-10*(k : ℤ)^2)*sig k*sig (n-k) := by
  have h : ∑ q ∈ space n, target n q = ∑ q ∈ space n, (3 * w n q + 3 * w n (flipQ q)) :=
    sum_congr rfl fun _ _ => by simp only [target, w, flipQ]; ring
  rw [← boundary n hn, ← expand, h, sum_add_distrib, flipSum n (3 * w n ·), ← mul_sum]
  ring

end OMA.P_mo_372258_c2

open OMA.S_mo_372258_c2 OMA.P_mo_372258_c2 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_372258_c2.main := by
  intro n hn
  have h := recurrence n (by omega)
  refine ⟨h,?_⟩
  have h' : (n : ℤ)^2 * ((n : ℤ)-1) * sig n = 2 * ((n : ℤ)^2 * a n - b n) := by
    rw [h,a,b,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hp : (n : ℤ)^2 * ((n : ℤ)-1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 (by omega)) (by omega)
  refine Iff.trans ?_ (mul_right_inj' hp)
  constructor <;> intro <;> linarith

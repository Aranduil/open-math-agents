import OMAStatements.S_oeis_a338095_c2
import Mathlib

/-!
# A338095. Translation of a finite interval and two sectors for three squares

The corrected conjectures are due to Zhi-Wei Sun. The approach to
the initial odd segment and the orthogonal change of variables
come from @PianothShaveck's A338095-c2 desk note.

Three bit sets give witnesses for the initial intervals, including
the entire interval where the largest allowable power of
four is B = 256 (B² ≤ 6m < 16B²).
In that interval we certify x+y+2z = 256 alone. Translating by
(d,d,2d,0) preserves 6m−B² and handles the same small residuals at
every larger scale.

There are no power parameters in the two remaining statements.
The congruences select the integral change of variables. The bounds
place the point on the correct side of three planes, making x,y,z
nonnegative, with no restriction needed for the sign of w.
-/

namespace OMA.R_oeis_a338095_c2_R1

theorem orRead (n : ℕ) (l : List ℕ) (f : ℕ → ℕ)
    (h : (l.foldr (fun i r => r ||| f i) 0).testBit n = true) :
    ∃ i ∈ l, (f i).testBit n = true := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨j,hj,b⟩ := ih h
      exact ⟨j,List.mem_cons_of_mem _ hj,b⟩
    · exact ⟨i,List.mem_cons_self,h⟩

theorem mask (d v : ℕ) (l : List ℕ)
    (base : ∀ i, v.testBit i = true → (i%d=0 ∨ i%d=2)) (n : ℕ)
    (hit : (l.foldr (fun (i r : ℕ) => r ||| (r <<< (d*2^i))) v).testBit n = true) :
    n%d=0 ∨ n%d=2 := by
  induction l generalizing n with
  | nil => exact base n hit
  | cons i l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at hit
    rcases hit with h|⟨h,h'⟩
    · exact ih n h
    have hm : n % d = (n - d*2^i) % d := by
      conv_lhs => rw [← Nat.sub_add_cancel h, Nat.add_mul_mod_self_left]
    rw [hm]
    exact ih _ h'

theorem covered (n l u v d a : ℕ) (r : List ℕ)
    (check : ((a ||| ((1 <<< l)-1) |||
      (r.foldr (fun (i b : ℕ) => b ||| (b <<< (d*2^i))) v)) &&&
      ((1 <<< u)-1)) = (1 <<< u)-1)
    (lo : l ≤ n) (hi : n < u) (h0 : n%d ≠ 0) (h2 : n%d ≠ 2)
    (base : ∀ i, v.testBit i = true → (i%d=0 ∨ i%d=2)) :
    a.testBit n = true := by
  have hh : (r.foldr (fun (i b : ℕ) => b ||| (b <<< (d*2^i))) v).testBit n = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    exact (mask d v r base n he).elim h0 h2
  have hb := congrArg (fun x : ℕ => x.testBit n) check
  simp only [Nat.testBit_and, Nat.testBit_or, hh, Bool.or_false] at hb
  simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hi,not_lt.mpr lo] using hb

theorem decode (n b : ℕ) (js : List ℕ) (wmax : ℕ)
    (hb : b%2=0)
    (h : let s := js.foldr (fun j r =>
         let M := b^(j+1)
         r ||| (List.range (M/2+1)).foldr (fun z p =>
           p ||| (List.range (M/2-z+1)).foldr (fun x q =>
             q ||| ((1 : ℕ) <<< (x*x+(M-2*z-x)*(M-2*z-x)+z*z))) 0) 0) 0
         ((List.range wmax).foldr (fun w r => r ||| (s <<< (w*w))) 0).testBit n = true) :
    ∃ x y z w j : ℕ, x ≤ y ∧ j ∈ js ∧ x+y+2*z=b^(j+1) ∧ n=x^2+y^2+z^2+w^2 := by
  dsimp only at h
  obtain ⟨w,_,hw⟩ := orRead _ _ _ h
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨j,hjs,hj⟩ := orRead _ _ _ hw.2
  obtain ⟨z,hz,hz'⟩ := orRead _ _ _ hj
  obtain ⟨x,hx,hx'⟩ := orRead _ _ _ hz'
  rw [List.mem_range] at hz hx
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    show (1 : ℕ) = 2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq] at hx'
  simp only [pow_zero] at hx'
  let M := b^(j+1)
  have he : M%2=0 := Nat.dvd_iff_mod_eq_zero.mp
    (dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr hb) (Nat.succ_ne_zero j))
  change z < M/2+1 at hz
  change x < M/2-z+1 at hx
  change _ ≤ _ ∧ _ = _ at hx'
  refine ⟨x,M-2*z-x,z,w,j,by omega,hjs,by unfold M; omega,?_⟩
  simp only [sq]
  have hw' := hw.1
  unfold M
  omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem oddStart (n : ℕ) (hn : n < 5420) :
    ∃ x y z w k : ℕ, x ≤ y ∧ 0 < k ∧ x+y+2*z=2^k ∧ 2*n+1=x^2+y^2+z^2+w^2 := by
  suffices ∃ x y z w j : ℕ, x ≤ y ∧ j ∈ List.range 7 ∧ x+y+2*z=2^(j+1) ∧
      2*n+1=x^2+y^2+z^2+w^2 by
    obtain ⟨x,y,z,w,j,h,_,l,e⟩ := this
    exact ⟨x,y,z,w,j+1,h,by omega,l,e⟩
  apply decode _ _ _ 105 (by decide)
  apply covered _ 0 10841 1 2 _ (List.range 13) _ (by omega) (by omega) (by omega) (by omega)
  · intro i h
    change (2^0 : ℕ).testBit i = true at h
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
    omega
  · decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem fourStart (n : ℕ) (lo : 10841 ≤ n) (hi : n < 10923)
    (h0 : n%8 ≠ 0) (h2 : n%8 ≠ 2) :
    ∃ x y z w k : ℕ, x ≤ y ∧ 0 < k ∧ x+y+2*z=4^k ∧ n=x^2+y^2+z^2+w^2 := by
  suffices ∃ x y z w j : ℕ, x ≤ y ∧ j ∈ List.range 3 ∧ x+y+2*z=4^(j+1) ∧
      n=x^2+y^2+z^2+w^2 by
    obtain ⟨x,y,z,w,j,h,_,l,e⟩ := this
    exact ⟨x,y,z,w,j+1,h,by omega,l,e⟩
  apply decode _ _ _ 105 (by decide)
  apply covered _ 10841 10923 5 8 _ (List.range 11) _ lo hi h0 h2
  · intro i h
    change ((2^0 : ℕ) ||| 2^2).testBit i = true at h
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at h
    omega
  · decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem window (n : ℕ) (lo : 10923 ≤ n) (hi : n < 174763)
    (h0 : n%8 ≠ 0) (h2 : n%8 ≠ 2) :
    ∃ x y z w : ℕ, x+y+2*z=256 ∧ n=x^2+y^2+z^2+w^2 := by
  suffices ∃ x y z w j : ℕ, x ≤ y ∧ j ∈ [3] ∧ x+y+2*z=4^(j+1) ∧
      n=x^2+y^2+z^2+w^2 by
    obtain ⟨x,y,z,w,j,_,hj,l,e⟩ := this
    simp only [List.mem_singleton] at hj
    subst j
    exact ⟨x,y,z,w,l,e⟩
  apply decode _ _ _ 419 (by decide)
  apply covered _ 10923 174763 5 8 _ (List.range 15) _ lo hi h0 h2
  · intro i h
    change ((2^0 : ℕ) ||| 2^2).testBit i = true at h
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at h
    omega
  · decide +kernel

theorem translate (m B : ℕ) (hB : B%6=4) (div8 : 8 ∣ B) (big : 256 ≤ B)
    (low : B^2 ≤ 6*m) (high : 6*m < B^2 + 983040) (h0 : m%8 ≠ 0) (h2 : m%8 ≠ 2) :
    ∃ x y z w : ℕ, x+y+2*z=B ∧ m=x^2+y^2+z^2+w^2 := by
  let d := (B-256)/6
  have E : B=256+6*d := by unfold d; omega
  have hd : 4 ∣ d := by omega
  let t := 512*d+6*d^2
  have et : B^2 = 65536+6*t := by unfold t; rw [E]; ring
  have dt : 8 ∣ t := by
    obtain ⟨a,ha⟩ := hd
    exact ⟨256*a+12*a^2,by unfold t; rw [ha]; ring⟩
  obtain ⟨x,y,z,w,h,e⟩ := window (m-t) (by omega) (by omega) (by omega) (by omega)
  have he : m=x^2+y^2+z^2+w^2+t := by omega
  refine ⟨x+d,y+d,z+2*d,w,by omega,?_⟩
  unfold t at he
  nlinarith [congrArg (fun u : ℕ => u*d) h]

/-- A sector with the last coordinate even. -/
def H1 : Prop := ∀ n : ℕ, 983040 ≤ n → n % 4 = 2 → n % 3 = 2 →
    ∃ (a b c : ℤ) (r : ℕ), (n : ℤ) = a^2+b^2+c^2 ∧ c%2=0 ∧
      (2*a+c)%3=2 ∧ (2*b+c)%3=1 ∧
      (r ≤ 1024 ∨ 15*r^2 ≤ n) ∧ -(r : ℤ) ≤ 2*a+c ∧ 2*b+c ≤ r ∧ a-b ≤ 2*(r : ℤ)

/-- The complementary orientation, with no parity condition on c. -/
def H2 : Prop := ∀ n : ℕ, 245760 ≤ n → (n % 4 = 1 ∨ n % 4 = 2) → n % 3 = 2 →
    ∃ (a b c : ℤ) (r : ℕ), (n : ℤ) = a^2+b^2+c^2 ∧
      (2*a+c)%3=1 ∧ (2*b+c)%3=2 ∧
      (r ≤ 512 ∨ 15*r^2 ≤ n) ∧ -(r : ℤ) ≤ 2*a+c ∧ 2*b+c ≤ r ∧ a-b ≤ 2*(r : ℤ)

lemma parity (x : ℤ) : x^2%4 = x%2 := by
  let k := x / 2
  rcases show x = 2*k ∨ x=2*k+1 by unfold k; omega with h|h
  · have eq : x^2 = 4*k^2 := by rw [h]; ring
    omega
  · have eq : x^2 = 4*(k^2+k)+1 := by rw [h]; ring
    omega

lemma liftPoint (m B : ℕ) (a b c : ℤ) (hB : B%6=4)
    (norm : 6*(m : ℤ)= (B : ℤ)^2+(a^2+b^2+c^2))
    (hc : c%2=0) (ha : (2*a+c)%3=2) (hb : (2*b+c)%3=1)
    (x0 : -(B : ℤ) ≤ 2*a+c) (y0 : 2*b+c ≤ B) (z0 : a-b ≤ 2*(B : ℤ)) :
    ∃ x y z w : ℕ, x+y+2*z=B ∧ m=x^2+y^2+z^2+w^2 := by
  have hp : a%2=b%2 := by
    have := parity (B : ℤ)
    have ea := parity a
    have eb := parity b
    have ec := parity c
    omega
  let x := (((B : ℤ)+2*a+c)/6).toNat
  let y := (((B : ℤ)-2*b-c)/6).toNat
  let z := ((2*(B : ℤ)-a+b)/6).toNat
  let w := ((a+b-2*c)/6).natAbs
  have ex : 6*(x : ℤ)=B+2*a+c := by unfold x; omega
  have ey : 6*(y : ℤ)=B-2*b-c := by unfold y; omega
  have ez : 6*(z : ℤ)=2*(B : ℤ)-a+b := by unfold z; omega
  have ew : (6*(w : ℤ))^2=(a+b-2*c)^2 := by
    rcases show 6*(w : ℤ) = a+b-2*c ∨ 6*(w : ℤ) = -(a+b-2*c) by unfold w; omega with h|h
    · rw [h]
    · rw [h,neg_sq]
  refine ⟨x,y,z,w,by omega,?_⟩
  zify
  have key : (6*(x : ℤ))^2+(6*(y : ℤ))^2+(6*(z : ℤ))^2+(6*(w : ℤ))^2 =
      6*((B : ℤ)^2+(a^2+b^2+c^2)) := by
    rw [ex,ey,ez,ew]
    ring
  linarith

lemma large (h₁ : H1) (h₂ : H2) (m : ℕ) (lo : 174763 ≤ m)
    (h0 : m%8 ≠ 0) (h2 : m%8 ≠ 2) :
    ∃ x y z w k : ℕ, 0 < k ∧ x+y+2*z=4^k ∧ m=x^2+y^2+z^2+w^2 := by
  let k := Nat.log 16 (6*m)
  let B := 4^k
  have hk : 5 ≤ k := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hb : 1024 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 4) hk
  have hB : B%6=4 := by
    have h (j : ℕ) : 4^(j+1)%6=4 := by
      induction j with
      | zero => decide
      | succ j ih => rw [pow_succ, Nat.mul_mod, ih]
    unfold B
    simpa only [show k-1+1=k by omega] using h (k-1)
  have b2 : B^2 = 16^k := by
    unfold B
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    rfl
  have low : B^2 ≤ 6*m := b2 ▸ Nat.pow_log_le_self 16 (by omega)
  have top : 6*m < 16 * B^2 := by
    rw [b2, Nat.mul_comm 16, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have db : 16 ∣ B^2 := b2 ▸ dvd_pow_self 16 (by omega : k ≠ 0)
  have res : B^2 % 3 = 1 := by
    rw [pow_two,Nat.mul_mod,show B%3=1 by omega]
  suffices ∃ x y z w : ℕ, x+y+2*z=B ∧ m=x^2+y^2+z^2+w^2 by
    obtain ⟨x,y,z,w,h,e⟩ := this
    exact ⟨x,y,z,w,k,by omega,h,e⟩
  by_cases small : 6*m < B^2+983040
  · have de : 8 ∣ B := by
      have h : 4^2 ∣ 4^k := pow_dvd_pow 4 (by omega)
      exact dvd_trans (by decide : 8 ∣ 4^2) h
    exact translate m B hB de (by omega) low small h0 h2
  by_cases odd : m%2=1
  · let N := 6*m-B^2
    have hN : 6*m=B^2+N := by unfold N; omega
    obtain ⟨a,b,c,r,en,hc,ha,hb',hs,hx,hy,hz⟩ := h₁ N (by omega) (by omega) (by omega)
    have hr : r ≤ B := by rcases hs with h|h; omega; nlinarith
    have E : 6*(m : ℤ) = (B : ℤ)^2+N := by exact_mod_cast hN
    rw [en] at E
    exact liftPoint m B a b c hB E hc ha hb' (by omega) (by omega) (by omega)
  · let N := (6*m-B^2)/4
    have hN : 6*m=B^2+4*N := by unfold N; omega
    obtain ⟨a,b,c,r,en,ha,hb',hs,hx,hy,hz⟩ := h₂ N (by omega) (by omega) (by omega)
    have hr : 2*r ≤ B := by rcases hs with h|h; omega; nlinarith
    have E : 6*(m : ℤ) = (B : ℤ)^2+4*(N : ℤ) := by exact_mod_cast hN
    rw [en] at E
    exact liftPoint m B (2*a) (2*b) (2*c) hB (by linarith) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)


theorem finishFour (h₁ : H1) (h₂ : H2) (m : ℕ) (lo : 10840 < m)
    (h0 : m%8 ≠ 0) (h2 : m%8 ≠ 2) :
    ∃ x y z w k : ℕ, 0 < k ∧ x+y+2*z=4^k ∧ m=x^2+y^2+z^2+w^2 := by
  by_cases tiny : m < 10923
  · obtain ⟨x,y,z,w,k,_,h,e⟩ := fourStart m lo tiny h0 h2
    exact ⟨x,y,z,w,k,h,e⟩
  by_cases small : m < 174763
  · obtain ⟨x,y,z,w,h,e⟩ := window m (by omega) small h0 h2
    exact ⟨x,y,z,w,4,by decide,h,e⟩
  exact large h₁ h₂ m (by omega) h0 h2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338095_c2.main := by
  intro h₁ h₂
  refine ⟨?_,finishFour h₁ h₂⟩
  intro n
  by_cases small : n < 5420
  · exact oddStart n small
  obtain ⟨x,y,z,w,k,h,e,s⟩ :=
    finishFour h₁ h₂ (2*n+1) (by omega) (by omega) (by omega)
  have he : 2^(2*k) = 4^k := by rw [pow_mul]; rfl
  rcases le_total x y with hxy|hyx
  · exact ⟨x,y,z,w,2*k,hxy,by omega,by omega,s⟩
  · exact ⟨y,x,z,w,2*k,hyx,by omega,by omega,by omega⟩

end OMA.R_oeis_a338095_c2_R1

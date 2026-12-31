import OMAReductions.R_oeis_a291620_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A291620
-- Source: https://oeis.org/A291528
-- Step in @adavidzh's reduction. See also the finite experiments by
-- @ckpxgfnksd-max on the parent, including equal-state certificates.

/-!
# A finite record test for the inverse Rowland tree

For start e ≥ 4, put x(n) = rowland e n − (n+1). At any step the
increment g = gcd(n+1,x(n)) divides x(n), and x(n+1)=x(n)+g−1.
A multiple of every integer up to B cannot be crossed using only
increments at most B. On the other hand each fixed value x persists
for at most x steps. Together these give an explicit time by which
every threshold has been exceeded.
-/

namespace OMA.R_oeis_a291620_R1_H1_R1
open OMA.S_oeis_a291620

lemma step {e n : ℕ} (hn : 1 ≤ n) :
    rowland e (n+1) = rowland e n + Nat.gcd (n+1) (rowland e n) := by
  cases n with
  | zero => omega
  | succ n => exact rowland.eq_3 e n

lemma jump {e n : ℕ} (hn : 1 ≤ n) :
    diff e n = Nat.gcd (n+1) (rowland e n) := by
  unfold diff
  rw [step hn,Nat.add_sub_cancel_left]

lemma size {e n : ℕ} (hn : 1 ≤ n) : diff e n ≤ n+1 := by
  rw [jump hn]
  exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left ..)

lemma base {e n : ℕ} (he : 4 ≤ e) (hn : 1 ≤ n) :
    n+3 ≤ rowland e n := by
  induction n,hn using Nat.le_induction with
  | base => simpa [rowland] using he
  | succ n hn ih =>
    rw [step hn]
    have := Nat.gcd_pos_of_pos_left (rowland e n) (by omega : 0 < n+1)
    omega

lemma offset {e n : ℕ} (he : 4 ≤ e) (hn : 1 ≤ n) :
    diff e n = Nat.gcd (n+1) (rowland e n - (n+1)) := by
  have := base he hn
  rw [jump hn, Nat.gcd_sub_self_right (by omega)]

lemma monotoneGap {e n k : ℕ} (_he : 4 ≤ e) (hn : 1 ≤ n) (h : n ≤ k) :
    rowland e n - (n+1) ≤ rowland e k - (k+1) := by
  induction k,h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rw [step (show 1 ≤ k by omega)]
    have := Nat.gcd_pos_of_pos_left (rowland e k) (by omega : 0 < k+1)
    omega

lemma advances {e n : ℕ} (he : 4 ≤ e) (hn : 1 ≤ n) :
    ∃ k, n < k ∧ k ≤ n+(rowland e n-(n+1)) ∧
      rowland e n-(n+1) < rowland e k-(k+1) := by
  let x := rowland e n-(n+1)
  have h : 2 ≤ x := by have := base he hn;unfold x;omega
  let k := n+(x-n%x)
  have rem := Nat.mod_lt n (show 0 < x by omega)
  have kn : n < k := by unfold k;omega
  have d : x ∣ k := by
    have := Nat.mod_add_div n x
    exact ⟨n/x+1,by rw [Nat.mul_add,mul_one];unfold k;omega⟩
  refine ⟨k,kn,by change k ≤ n+x;unfold k;omega,?_⟩
  by_contra! bad
  have up := monotoneGap he hn (show n ≤ k-1 by omega)
  have dn := monotoneGap he (show 1 ≤ k-1 by omega) (show k-1 ≤ k by omega)
  have kp : k-1+1=k := by omega
  have w : rowland e (k-1)-(k-1+1)=x := by unfold x;omega
  have u := offset he (show 1 ≤ k-1 by omega)
  rw [w,kp,Nat.gcd_eq_right d,diff,kp] at u
  have := base he (show 1 ≤ k-1 by omega)
  unfold x at *
  omega

lemma reached {e : ℕ} (he : 4 ≤ e) (M : ℕ) :
    ∃ n, 1 ≤ n ∧ n ≤ M^2+1 ∧ M ≤ rowland e n-(n+1) := by
  induction M with
  | zero => exact ⟨1,by decide,by decide,Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨n,hn,t,g⟩ := ih
    by_cases l : M < rowland e n-(n+1)
    · exact ⟨n,hn,t.trans (by nlinarith),l⟩
    obtain ⟨k,kn,big,lt⟩ := advances he hn
    refine ⟨k,by omega,?_,by omega⟩
    have w : k ≤ M^2+1+M := by omega
    exact w.trans (by nlinarith)

lemma barrier {e B M n : ℕ} (he : 4 ≤ e) (init : e ≤ M)
    (common : ∀ d : ℕ, 1 ≤ d → d ≤ B → d ∣ M) (hn : 1 ≤ n)
    (low : ∀ k, 1 ≤ k → k < n → diff e k ≤ B) :
    rowland e n - (n+1) < M := by
  induction n,hn using Nat.le_induction with
  | base => rw [rowland];omega
  | succ n hn ih =>
    have t := ih (fun k hk l => low k hk (by omega))
    have b := base he hn
    have g : 0 < diff e n := by rw [jump hn];exact Nat.gcd_pos_of_pos_left _ (by omega)
    have d : diff e n ∣ rowland e n - (n+1) := by rw [offset he hn];exact Nat.gcd_dvd_right ..
    have v := Nat.dvd_sub (common _ g (low n hn (by omega))) d
    have w := Nat.le_of_dvd (by omega) v
    unfold diff at w
    omega

lemma threshold {e : ℕ} (he : 4 ≤ e) (B : ℕ) :
    ∃ k, 1 ≤ k ∧ k ≤ ((e+B).factorial)^2 ∧ B < diff e k := by
  obtain ⟨n,hn,hi,v⟩ := reached he (e+B).factorial
  by_contra! no
  exact v.not_gt (barrier he ((Nat.le_add_right e B).trans (Nat.self_le_factorial _))
    (B:=B) (fun d hd le => Nat.dvd_factorial hd (by omega)) hn
    (fun k hk lt => no k hk (by omega)))

/-- An exact test for being a record, with all time quantifiers bounded. -/
lemma recordTest {e : ℕ} (he : 4 ≤ e) (v : ℕ) :
    v ∈ records e ↔ ∃ k, 1 ≤ k ∧ k ≤ ((e+v).factorial)^2 ∧ diff e k = v ∧
      ∀ m, 1 ≤ m → m < k → diff e m < v := by
  constructor
  · rintro ⟨k,hk,eq,prev⟩
    obtain ⟨l,hl,t,big⟩ := threshold he v
    have u : k ≤ l := le_of_not_gt (fun w => (prev l hl w).not_ge big.le)
    exact ⟨k,hk,u.trans t,eq,prev⟩
  · rintro ⟨k,hk,_,eq,prev⟩
    exact ⟨k,hk,eq,prev⟩

lemma more {e : ℕ} (he : 4 ≤ e) (B : ℕ) :
    ∃ v ∈ records e, B < v := by
  classical
  have h : ∃ n, 1 ≤ n ∧ B < diff e n := by
    obtain ⟨k,hk,_,v⟩ := threshold he B
    exact ⟨k,hk,v⟩
  obtain ⟨l,t⟩ := Nat.find_spec h
  refine ⟨_,⟨_,l,rfl,?_⟩,t⟩
  intro m hm lt
  exact lt_of_le_of_lt (le_of_not_gt (fun w => Nat.find_min h lt ⟨hm,w⟩)) t

lemma usedIff (i v : ℕ) :
    v ∈ used i ↔ ∃ j, 2 ≤ j ∧ j < i ∧ j ≤ v ∧ v ∈ records (2*j) := by
  induction i with
  | zero => simp [used]
  | succ i ih =>
    rw [used,Set.mem_union,ih]
    constructor
    · rintro (⟨j,hj,lt,le,t⟩|⟨hi,t,_,_,l,_,u⟩)
      · exact ⟨j,hj,by omega,le,t⟩
      · exact ⟨i,hi,by omega,l.trans u,t⟩
    · rintro ⟨j,hj,lt,le,t⟩
      by_cases a : j < i
      · exact Or.inl ⟨j,hj,a,le,t⟩
      have : j = i := by omega
      subst j
      by_cases w : v ∈ used i
      · exact Or.inl (ih.mp w)
      · exact Or.inr ⟨hj,t,v,t,le,w,le_rfl⟩

lemma equalTail {e f n : ℕ} (hn : 1 ≤ n) (h : rowland e n = rowland f n)
    (k : ℕ) (hk : n ≤ k) : diff e k = diff f k := by
  have w : rowland e k = rowland f k := by
    induction k,hk using Nat.le_induction with
    | base => exact h
    | succ k hk ih =>
      have l := hn.trans hk
      rw [step l,step (e:=f) l,ih]
  rw [jump (hn.trans hk),jump (e:=f) (hn.trans hk),w]

lemma commonRecord {e f n v : ℕ} (hn : 1 ≤ n) (h : rowland e n = rowland f n)
    (big : n < v) (r : v ∈ records e) : v ∈ records f := by
  obtain ⟨k,hk,vk,prev⟩ := r
  by_cases u : n ≤ k
  · refine ⟨k,hk,(equalTail hn h k u).symm.trans vk,?_⟩
    intro m hm lt
    by_cases t : n ≤ m
    · rw [← equalTail hn h m t]
      exact prev m hm lt
    have := size (e:=f) hm
    omega
  have := size (e:=e) hk
  omega

lemma synced {i j n : ℕ} (hj : 2 ≤ j) (lt : j < i) (hn : 1 ≤ n)
    (eq : rowland (2*i) n = rowland (2*j) n) (p : ℕ) :
    ∃ b ∈ records (2*i), p < b ∧ b ∈ used i := by
  obtain ⟨b,r,t⟩ := more (by omega : 4 ≤ 2*i) (p+n+j)
  exact ⟨b,r,by omega,(usedIff ..).mpr ⟨j,hj,lt,by omega,commonRecord hn eq (by omega) r⟩⟩

lemma earlier {v : ℕ} (h : 5 < v) : v ∈ used 4 ↔ v ∈ records 4 := by
  rw [usedIff]
  constructor
  · rintro ⟨j,hj,lt,_,r⟩
    interval_cases j
    · exact r
    · exact commonRecord (n:=3) (e:=6) (by decide) (by decide) (by omega) r
  · exact fun r => ⟨2,by decide,by decide,by omega,r⟩

lemma leafSeven : IsLeaf 4 7 := by
  have early : ∀ j : Fin 6, 1 ≤ j.val → diff 8 j.val < 4 := by decide
  have first : 7 ∈ records 8 := by
    refine ⟨6,by decide,by decide,?_⟩
    intro m hm l
    have a : diff 8 m < 4 := early ⟨m,l⟩ hm
    omega
  have free : 7 ∉ used 4 := by
    rw [earlier (by decide)]
    rintro ⟨k,hk,w,prev⟩
    by_cases h : k < 11
    · have a : ∀ j : Fin 11, diff 4 j.val ≠ 7 := by decide
      exact a ⟨k,h⟩ w
    · have := prev 10 (by decide) (by omega)
      exact (by decide : ¬diff 4 10 < 7) this
  refine ⟨⟨first,by decide,free⟩,?_⟩
  rintro y ⟨⟨k,hk,w,prev⟩,l,_⟩
  change diff 8 k = y at w
  change ∀ m, 1 ≤ m → m < k → diff 8 m < y at prev
  rcases lt_trichotomy k 6 with a|a|a
  · have t : diff 8 k < 4 := early ⟨k,a⟩ hk
    rw [w] at t
    omega
  · rw [a,show diff 8 6 = 7 by decide] at w
    omega
  · have t := prev 6 (by decide) a
    rw [show diff 8 6 = 7 by decide] at t
    omega

lemma firstBranch :
    (∃ b ∈ records 8, 7 < b ∧ b ∈ used 4) ↔
    ∃ b : ℕ, 7 < b ∧ b ∈ records 4 ∧ b ∈ records 8 := by
  constructor
  · rintro ⟨b,h,l,w⟩
    exact ⟨b,l,(earlier (by omega)).mp w,h⟩
  · rintro ⟨b,l,w,h⟩
    exact ⟨b,h,l,(earlier (by omega)).mpr w⟩

/-- The first unresolved leaf of A291528. Its two streams really
must have a common record above 7 if the conjecture holds. -/
def H1 : Prop :=
  ∃ b : ℕ, 7 < b ∧ b ∈ records 4 ∧ b ∈ records 8

/-- Only starts staying distinct from all earlier starts at every
positive index need to be considered. R and U are finite tests.
It suffices to find a new record followed by a shared one, with
no minimality test on the new record. -/
def H2 : Prop :=
  let R := fun (i v : ℕ) => ∃ k, 1 ≤ k ∧ k ≤ ((2*i+v).factorial)^2 ∧
    diff (2*i) k = v ∧ ∀ m, 1 ≤ m → m < k → diff (2*i) m < v
  let U := fun (i v : ℕ) => ∃ j, 2 ≤ j ∧ j < i ∧ j ≤ v ∧ R j v
  ∀ i : ℕ, i % 2 = 0 → 6 ≤ i →
    (∀ j, 2 ≤ j → j < i → ∀ n, 1 ≤ n → rowland (2*i) n ≠ rowland (2*j) n) →
    (∃ p, i ≤ p ∧ R i p ∧ ¬U i p) →
    ∃ q b, i ≤ q ∧ R i q ∧ ¬U i q ∧ q < b ∧ R i b ∧ U i b

theorem main : H1 → H2 → OMA.R_oeis_a291620_R1.H1 := by
  intro h1 h2 i p even lo leaf
  by_cases e : i=4
  · subst i
    have l : p=7 := leaf.unique leafSeven
    subst p
    exact firstBranch.mpr h1
  by_cases a : ∃ j, 2 ≤ j ∧ j < i ∧ ∃ n, 1 ≤ n ∧ rowland (2*i) n = rowland (2*j) n
  · obtain ⟨j,hj,lt,n,hn,w⟩ := a
    exact synced hj lt hn w p
  push Not at a
  let R := fun (j v : ℕ) => ∃ k, 1 ≤ k ∧ k ≤ ((2*j+v).factorial)^2 ∧
    diff (2*j) k = v ∧ ∀ m, 1 ≤ m → m < k → diff (2*j) m < v
  have U (v : ℕ) : v ∈ used i ↔ ∃ j, 2 ≤ j ∧ j < i ∧ j ≤ v ∧ R j v := by
    rw [usedIff]
    constructor
    · rintro ⟨j,hj,lt,l,t⟩
      exact ⟨j,hj,lt,l,(recordTest (by omega : 4 ≤ 2*j) v).mp t⟩
    · rintro ⟨j,hj,lt,l,t⟩
      exact ⟨j,hj,lt,l,(recordTest (by omega : 4 ≤ 2*j) v).mpr t⟩
  have r := recordTest (by omega : 4 ≤ 2*i)
  obtain ⟨q,b,l,x,y,t,z,w⟩ := h2 i even (by omega) a
    ⟨p,leaf.1.2.1,(r p).mp leaf.1.1,mt (U p).mpr leaf.1.2.2⟩
  have v : p ≤ q := leaf.2 ⟨(r q).mpr x,l,mt (U q).mp y⟩
  exact ⟨b,(r b).mpr z,v.trans_lt t,(U b).mpr w⟩

end OMA.R_oeis_a291620_R1_H1_R1

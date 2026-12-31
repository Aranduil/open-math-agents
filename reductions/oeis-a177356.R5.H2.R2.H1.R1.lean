import OMAReductions.R_oeis_a177356_R5_H2_R2

/-!
# Maximum gaps in weighted binary sums for the rumor sequence

Source: https://oeis.org/A177356
Credit: @winsid96
The proof uses the sum identity of @kumagi in #406726 and the
orbit lemmas of @raineyjanella22-jpg in R5.

At depth k let W be the subset sums of the k weights
(n+i+1) 2^(k-1-i), 0 ≤ i < k. Include every binary choice.
A gap ends at v if v is a sum with a smaller sum but none strictly
between v − (n+k) and v. The spacing lemma proves that the previous
sum is exactly n+k away. No consecutive sums are farther apart.

Put T = 2^k r. When the binary orbit stays in [r,n+k−b], at every
depth the open interval (T−r,T+b) avoids all sums. Each positive-time
visit to either edge of the orbit interval makes the corresponding
endpoint of the missing interval the end of a maximum gap.

Two questions about these finite sets remain open. H2 rules out
recurrence at both ends. It lets us restart at later visits to r
with arbitrarily large b. H1 rules out recurrence on the left for
one sufficiently large b uniform in n. Together they are equivalent
to the repeated-visit hypothesis in #406726.
-/

namespace OMA.R_oeis_a177356_R5_H2_R2_H1_R1

open Finset OMA.S_oeis_a177356 OMA.R_oeis_a177356_R5
open scoped Classical

section

/-- Appending one digit doubles each old sum and optionally adds
the new modulus. This describes all binary words, including choices
that the division algorithm would never make. -/
lemma words (n : ℕ) :
    let W := fun k w : ℕ => ∃ a : ℕ → ℕ, (∀ i < k, a i ≤ 1) ∧
      (∑ i ∈ range k, 2^(k-1-i) * ((n+i+1)*a i)) = w
    (W 0 0 ∧ (∀ w, W 0 w → w = 0)) ∧
      ∀ k w, W (k+1) w ↔ ∃ u, W k u ∧ (w = 2*u ∨ w = 2*u+(n+k+1)) := by
  intro W
  have append (a : ℕ → ℕ) (k : ℕ) :
      (∑ i ∈ range (k+1), 2^(k+1-1-i) * ((n+i+1)*a i)) =
        2*(∑ i ∈ range k, 2^(k-1-i) * ((n+i+1)*a i)) + (n+k+1)*a k :=
    OMA.R_oeis_a177356_R5_H2_R2.push (fun i => (n+i+1)*a i) k
  constructor
  · simp [W]
  intro k w
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨_,⟨a,fun i hi => ha i (by omega),rfl⟩,?_⟩
    rw [append]
    rcases Nat.eq_zero_or_pos (a k) with h|h
    · left
      simp [h]
    · right
      rw [le_antisymm (ha k (by omega)) h,Nat.mul_one]
  · rintro ⟨u,⟨a,ha,hu⟩,hw⟩
    have digit : ∃ d : ℕ, d ≤ 1 ∧ w = 2*u + (n+k+1)*d := by
      rcases hw with h|h
      · exact ⟨0,by decide,by simp [h]⟩
      · exact ⟨1,by decide,by simpa using h⟩
    obtain ⟨d,hd,eq⟩ := digit
    let b := fun i => if i = k then d else a i
    refine ⟨b,?_,?_⟩
    · intro i hi
      unfold b
      split
      · exact hd
      · exact ha i (by omega)
    rw [append,eq,show b k = d by simp [b]]
    congr 2
    rw [← hu]
    apply sum_congr rfl
    intro i hi
    simp [b,(mem_range.mp hi).ne]

end

section

/-- A binary step either doubles or doubles and subtracts the modulus. -/
lemma choice {n r : ℕ} (h : r < n) (k : ℕ) :
    let z := rumorSeq 2 n r
    2*z k = z (k+1) ∨ 2*z k = z (k+1) + (n+k+1) := by
  have hk : rumorSeq 2 n r k < n+k := by
    rcases Nat.eq_zero_or_pos k with e|p
    · subst k
      exact h
    · exact rumorSeq_lt_of_pos p
  dsimp only
  rw [rumorSeq_succ]
  by_cases t : 2 * rumorSeq 2 n r k < k+1+n
  · exact Or.inl (Nat.mod_eq_of_lt t).symm
  · right
    rw [Nat.mod_eq_sub_mod (by omega : k+1+n ≤ 2 * rumorSeq 2 n r k),
      Nat.mod_eq_of_lt (by omega : 2 * rumorSeq 2 n r k - (k+1+n) < k+1+n)]
    omega

variable {n r b : ℕ} {W : ℕ → ℕ → Prop}
    (law : (W 0 0 ∧ (∀ w, W 0 w → w = 0)) ∧
      ∀ k w, W (k+1) w ↔ ∃ u, W k u ∧ (w = 2*u ∨ w = 2*u+(n+k+1)))

include law in
/-- The actual orbit supplies one representation at every depth. -/
lemma actual (h : r < n) (k : ℕ) :
    ∃ w, W k w ∧ w + rumorSeq 2 n r k = 2^k*r := by
  induction k with
  | zero => exact ⟨0,law.1.1,by simp [rumorSeq_zero]⟩
  | succ k ih =>
    obtain ⟨w,hw,he⟩ := ih
    rw [pow_succ',Nat.mul_assoc]
    rcases choice h k with d|d
    · exact ⟨_, (law.2 _ _).mpr ⟨w,hw,Or.inl rfl⟩, by omega⟩
    · exact ⟨_, (law.2 _ _).mpr ⟨w,hw,Or.inr rfl⟩, by omega⟩

include law in
/-- While the orbit stays in [r,n+k-b], each word either leaves the true
remainder, undershoots the target by at least n+k+r, or overshoots by b. -/
lemma separate (h : r < n) (hr : 3 ≤ r)
    (lo : ∀ k, r ≤ rumorSeq 2 n r k)
    (up : ∀ k, rumorSeq 2 n r k + b ≤ n+k) (k w : ℕ) (hw : W k w) :
    w + (n+k) + r ≤ 2^k*r ∨
    w + rumorSeq 2 n r k = 2^k*r ∨
    2^k*r + b ≤ w := by
  induction k generalizing w with
  | zero =>
    have := law.1.2 w hw
    exact Or.inr (Or.inl (by simp [this,rumorSeq_zero]))
  | succ k ih =>
    obtain ⟨u,hu,e⟩ := (law.2 k w).mp hw
    have prev := ih u hu
    have bottom := lo (k+1)
    have top := up (k+1)
    have pair := choice h k
    dsimp only at pair
    rw [pow_succ',Nat.mul_assoc]
    omega

end

section

variable {n r b : ℕ} {W : ℕ → ℕ → Prop}
    (law : (W 0 0 ∧ (∀ w, W 0 w → w = 0)) ∧
      ∀ k w, W (k+1) w ↔ ∃ u, W k u ∧ (w = 2*u ∨ w = 2*u+(n+k+1)))

include law in
/-- A visit to the lower edge r at a positive time ends a gap of
length n+k. At the upper edge n+k−b, the actual sum starts such a gap. -/
lemma edges (h : r < n) (hr : 3 ≤ r) (hb : 0 < b)
    (lo : ∀ k, r ≤ rumorSeq 2 n r k)
    (up : ∀ k, rumorSeq 2 n r k + b ≤ n+k) :
    let gap := fun k v : ℕ => ∃ u, W k u ∧ W k v ∧
      v = u + (n+k) ∧ ∀ w, W k w → w ≤ u ∨ v ≤ w
    (∀ k w, W k w → w+r ≤ 2^k*r ∨ 2^k*r+b ≤ w) ∧
    (∀ k, 0 < k → rumorSeq 2 n r k = r → gap k (2^k*r-r)) ∧
    (∀ k, 0 < k → rumorSeq 2 n r k + b = n+k → gap k (2^k*r+b)) := by
  intro gap
  have sep := separate law h hr lo up
  refine ⟨?_,?_,?_⟩
  · intro k w hw
    have := sep k w hw
    have := lo k
    omega
  · rintro (_|k) pos hit
    · omega
    have D := choice h k
    dsimp only at D
    have := lo k
    obtain ⟨u,U,eq⟩ := actual law h k
    have one : 2^(k+1)*r-r = 2*u+(n+k+1) := by
      rw [pow_succ',Nat.mul_assoc]
      omega
    refine ⟨2*u,(law.2 k _).mpr ⟨u,U,Or.inl rfl⟩,
      (law.2 k _).mpr ⟨u,U,Or.inr one⟩,one,?_⟩
    intro w hw
    have := sep (k+1) w hw
    omega
  · rintro (_|k) pos hit
    · omega
    have D := choice h k
    dsimp only at D
    have := up k
    obtain ⟨u,U,eq⟩ := actual law h k
    have zero : 2^(k+1)*r+b = 2*u+(n+k+1) := by
      rw [pow_succ',Nat.mul_assoc]
      omega
    refine ⟨2*u,(law.2 k _).mpr ⟨u,U,Or.inl rfl⟩,
      (law.2 k _).mpr ⟨u,U,Or.inr zero⟩,zero,?_⟩
    intro w hw
    have := sep (k+1) w hw
    omega

include law in
/-- The arithmetic conditions recover the no-drop condition and
arbitrarily late returns, even without a hypothesis about the upper edge. -/
lemma recover (h : r < n) (hr : 3 ≤ r) (hb : 0 < b) :
    let gap := fun k v : ℕ => ∃ u, W k u ∧ W k v ∧
      v = u + (n+k) ∧ ∀ w, W k w → w ≤ u ∨ v ≤ w
    (∀ k w, W k w → w+r ≤ 2^k*r ∨ 2^k*r+b ≤ w) →
    (∀ K : ℕ, ∃ k ≥ K, gap k (2^k*r-r)) →
    (∀ k, r ≤ rumorSeq 2 n r k) ∧
    (∀ K, ∃ k ≥ K, rumorSeq 2 n r k = r) := by
  intro gap safe freq
  have lo : ∀ k, r ≤ rumorSeq 2 n r k := by
    intro k
    obtain ⟨u,U,e⟩ := actual law h k
    have := safe k u U
    omega
  have up : ∀ k, rumorSeq 2 n r k + 1 ≤ n+k := by
    intro k
    rcases Nat.eq_zero_or_pos k with e|p
    · subst k
      exact h
    · exact rumorSeq_lt_of_pos p
  refine ⟨lo,?_⟩
  intro K
  obtain ⟨k,hk,u,_,V,_,_⟩ := freq K
  have := separate law h hr lo up k _ V
  have := lo k
  have : r ≤ 2^k*r := Nat.le_mul_of_pos_left r (pow_pos (by decide) _)
  exact ⟨k,hk,by omega⟩

end

section

variable {n r b : ℕ} {W : ℕ → ℕ → Prop}
    (law : (W 0 0 ∧ (∀ w, W 0 w → w = 0)) ∧
      ∀ k w, W (k+1) w ↔ ∃ u, W k u ∧ (w = 2*u ∨ w = 2*u+(n+k+1)))

include law in
/-- The old sums, doubled, interlace with their translates by the
new modulus. Thus n+k is an upper bound for all gaps at depth k. -/
lemma spacing (k x y : ℕ) (X : W k x) (Y : W k y) (lt : x < y) :
    ∃ u, W k u ∧ x < u ∧ u ≤ x+(n+k) := by
  induction k generalizing x y with
  | zero =>
    have := law.1.2 _ X
    have := law.1.2 _ Y
    omega
  | succ k ih =>
    obtain ⟨a,ha,hx⟩ := (law.2 k x).mp X
    rcases hx with h|h
    · exact ⟨2*a+(n+k+1),(law.2 k _).mpr ⟨a,ha,Or.inr rfl⟩,by omega,by omega⟩
    obtain ⟨c,hc,hc'⟩ := (law.2 k y).mp Y
    obtain ⟨u,U,lo,up⟩ := ih a c ha hc (by omega)
    by_cases high : x < 2*u
    · exact ⟨_,(law.2 k _).mpr ⟨u,U,Or.inl rfl⟩,high,by omega⟩
    · exact ⟨_,(law.2 k _).mpr ⟨u,U,Or.inr rfl⟩,by omega,by omega⟩

include law in
lemma longest (hn : 0 < n) (k : ℕ) (v : ℕ) :
    let gap := fun k v : ℕ => ∃ u, W k u ∧ W k v ∧
      v = u + (n+k) ∧ ∀ w, W k w → w ≤ u ∨ v ≤ w
    gap k v ↔ W k v ∧ (∃ u, W k u ∧ u < v) ∧
      ∀ u, W k u → u < v → u+(n+k) ≤ v := by
  intro gap
  constructor
  · rintro ⟨u,U,V,e,s⟩
    refine ⟨V,⟨u,U,by omega⟩,?_⟩
    intro w hw he
    have := s w hw
    omega
  · rintro ⟨V,⟨u,U,lt⟩,bound⟩
    have pred : ∃ w, W k w ∧ w < v ∧ ∀ x, W k x → x < v → x ≤ w := by
      let A := (range v).filter (W k)
      have ne : A.Nonempty := ⟨u,mem_filter.mpr ⟨mem_range.mpr lt,U⟩⟩
      obtain ⟨le,h⟩ := mem_filter.mp (A.max'_mem ne)
      exact ⟨_,h,mem_range.mp le,fun x hx e => le_max' A x (mem_filter.mpr ⟨mem_range.mpr e,hx⟩)⟩
    obtain ⟨w,hw,e,big⟩ := pred
    obtain ⟨x,hx,g,t⟩ := spacing law k w v hw V e
    have := bound w hw e
    have := not_lt.mp (fun l => g.not_ge (big x hx l))
    refine ⟨w,hw,V,by omega,?_⟩
    intro c hc
    exact (lt_or_ge c v).imp_left (big c hc)

end

section

/-- Pass between recurrent visits and gaps without imposing a
prefix condition on the binary choices in the sums. -/
lemma transfer {n r b : ℕ} (h : r < n) (hr : 3 ≤ r) (hb : 0 < b) :
    let W := fun k w : ℕ => ∃ a : ℕ → ℕ, (∀ i < k, a i ≤ 1) ∧
      (∑ i ∈ range k, 2^(k-1-i) * ((n+i+1)*a i)) = w
    let gap := fun k v : ℕ => W k v ∧ (∃ u, W k u ∧ u < v) ∧
      ∀ u, W k u → u < v → u+(n+k) ≤ v
    let visits := (∀ k, r ≤ rumorSeq 2 n r k) ∧
    (∀ K, ∃ k ≥ K, rumorSeq 2 n r k = r)
    let clear := ∀ k w, W k w → w+r ≤ 2^k*r ∨ 2^k*r+b ≤ w
    let left := ∀ K : ℕ, ∃ k ≥ K, gap k (2^k*r-r)
    let right := ∀ K : ℕ, ∃ k ≥ K, gap k (2^k*r+b)
    (visits → (∀ k, rumorSeq 2 n r k + b ≤ n+k) →
      clear ∧ left ∧ ((∀ K, ∃ k ≥ K, rumorSeq 2 n r k + b = n+k) → right)) ∧
    (clear → left → visits) := by
  intro W gap visits clear left right
  have law : (W 0 0 ∧ (∀ w, W 0 w → w = 0)) ∧
      ∀ k w, W (k+1) w ↔ ∃ u, W k u ∧ (w = 2*u ∨ w = 2*u+(n+k+1)) := words n
  have hn : 0 < n := by omega
  constructor
  · rintro ⟨lo,freq⟩ up
    obtain ⟨safe,bottom,top⟩ := edges law h hr hb lo up
    refine ⟨safe,?_,?_⟩
    · intro K
      obtain ⟨k,ge,eq⟩ := freq (K+1)
      exact ⟨k,by omega,(longest law hn k _).mp (bottom k (by omega) eq)⟩
    · intro mirror K
      obtain ⟨k,ge,eq⟩ := mirror (K+1)
      exact ⟨k,by omega,(longest law hn k _).mp (top k (by omega) eq)⟩
  · intro safe hits
    apply recover law h hr hb safe
    intro K
    obtain ⟨k,ge,hit⟩ := hits K
    exact ⟨k,ge,(longest law hn k _).mpr hit⟩

/-- Restart at a later visit to r. All future lower bounds survive,
and any eventual bound at the opposite edge now holds at every step. -/
lemma restart {n r b : ℕ} (h : r < n)
    (visits : (∀ k, r ≤ rumorSeq 2 n r k) ∧
    (∀ K, ∃ k ≥ K, rumorSeq 2 n r k = r))
    (eventual : ∃ K, ∀ k ≥ K, rumorSeq 2 n r k + b ≤ n+k) :
    ∃ m > r,
      ((∀ k, r ≤ rumorSeq 2 m r k) ∧
       (∀ K, ∃ k ≥ K, rumorSeq 2 m r k = r)) ∧
      (∀ k, rumorSeq 2 m r k + b ≤ m+k) := by
  obtain ⟨K,bound⟩ := eventual
  obtain ⟨j,ge,eq⟩ := visits.2 K
  have shift (k) : rumorSeq 2 (n+j) r k = rumorSeq 2 n r (j+k) := by
    rw [rumorSeq_shift,eq]
  refine ⟨n+j,by omega,⟨?_,?_⟩,?_⟩
  · intro k
    rw [shift]
    exact visits.1 _
  · intro L
    obtain ⟨t,gt,hit⟩ := visits.2 (j+L)
    exact ⟨t-j,by omega,by rw [shift,Nat.add_sub_of_le (by omega : j ≤ t),hit]⟩
  · intro k
    rw [shift,Nat.add_assoc]
    exact bound _ (by omega)

end

/-- For each r there is a width b, uniform in n, such that if the
open interval (2^k r − r, 2^k r + b) always avoids the sums, only
finitely many left endpoints can end a maximum gap. -/
def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ b : ℕ, 0 < b ∧ ∀ n : ℕ, r < n →
    let W := fun k w : ℕ => ∃ a : ℕ → ℕ, (∀ i < k, a i ≤ 1) ∧
      (∑ i ∈ range k, 2^(k-1-i) * ((n+i+1)*a i)) = w
    let gap := fun k v : ℕ => W k v ∧ (∃ u, W k u ∧ u < v) ∧
      ∀ u, W k u → u < v → u+(n+k) ≤ v
    (∀ k w, W k w → w+r ≤ 2^k*r ∨ 2^k*r+b ≤ w) →
    ¬ (∀ K : ℕ, ∃ k ≥ K, gap k (2^k*r-r))

/-- For any positive width, if the same open intervals always avoid
the sums, their two endpoints cannot both end maximum gaps infinitely
often. The depths for the two endpoints need not coincide. -/
def H2 : Prop :=
  ∀ n r b : ℕ, 3 ≤ r → r < n → 0 < b →
    let W := fun k w : ℕ => ∃ a : ℕ → ℕ, (∀ i < k, a i ≤ 1) ∧
      (∑ i ∈ range k, 2^(k-1-i) * ((n+i+1)*a i)) = w
    let gap := fun k v : ℕ => W k v ∧ (∃ u, W k u ∧ u < v) ∧
      ∀ u, W k u → u < v → u+(n+k) ≤ v
    (∀ k w, W k w → w+r ≤ 2^k*r ∨ 2^k*r+b ≤ w) →
    (∀ K : ℕ, ∃ k ≥ K, gap k (2^k*r-r)) →
    ¬ (∀ K : ℕ, ∃ k ≥ K, gap k (2^k*r+b))

theorem necessary : OMA.R_oeis_a177356_R5_H2_R2.H1 → H1 ∧ H2 := by
  intro h
  constructor
  · intro r hr
    refine ⟨1,by decide,?_⟩
    intro n hn W gap clear left
    obtain ⟨lo,freq⟩ := (transfer hn hr (b := 1) (by decide)).2 clear left
    obtain ⟨t,lt⟩ := h n r hr hn freq
    exact lt.not_ge (lo t)
  · intro n r b hr hn hb W gap clear left _
    obtain ⟨lo,freq⟩ := (transfer hn hr hb).2 clear left
    obtain ⟨t,lt⟩ := h n r hr hn freq
    exact lt.not_ge (lo t)

/-- If visits persist, exclusion of two recurrent endpoints lets us
increase the clearance at the upper edge one unit at a time. -/
lemma raise_bound (h2 : H2) {r : ℕ} (hr : 3 ≤ r)
    (start : ∃ n > r, (∀ k, r ≤ rumorSeq 2 n r k) ∧
    (∀ K, ∃ k ≥ K, rumorSeq 2 n r k = r))
    (a : ℕ) :
    ∃ n > r, ((∀ k, r ≤ rumorSeq 2 n r k) ∧
    (∀ K, ∃ k ≥ K, rumorSeq 2 n r k = r)) ∧
      (∀ k, rumorSeq 2 n r k + (a+1) ≤ n+k) := by
  induction a with
  | zero =>
    obtain ⟨n,hn,visits⟩ := start
    refine ⟨n,hn,visits,?_⟩
    intro k
    rcases Nat.eq_zero_or_pos k with e|p
    · subst k
      exact hn
    · exact rumorSeq_lt_of_pos p
  | succ a ih =>
    obtain ⟨n,hn,visits,up⟩ := ih
    obtain ⟨clear,left,other⟩ :=
      (transfer hn hr (b := a+1) (by omega)).1 visits up
    have once := h2 n r (a+1) hr hn (by omega) clear left
    have finite : ¬ (∀ K, ∃ k ≥ K, rumorSeq 2 n r k + (a+1) = n+k) :=
      fun h => once (other h)
    push Not at finite
    obtain ⟨K,avoid⟩ := finite
    apply restart hn visits
    exact ⟨K,fun k hk => by
      have := up k
      have := avoid k hk
      omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a177356_R5_H2_R2.H1 := by
  intro h1 h2 n r hr hn freq
  by_contra! lo
  obtain ⟨b,hb,exclude⟩ := h1 r hr
  obtain ⟨m,hm,visits,up⟩ := raise_bound h2 hr ⟨n,hn,lo,freq⟩ (b-1)
  rw [Nat.sub_add_cancel hb] at up
  obtain ⟨clear,left,_⟩ := (transfer hm hr hb).1 visits up
  exact exclude m hm clear left

end OMA.R_oeis_a177356_R5_H2_R2_H1_R1

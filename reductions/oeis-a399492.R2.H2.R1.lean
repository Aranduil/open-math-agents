import OMAReductions.R_oeis_a399492_R2

/-!
# A399492. A uniform packing estimate for nonadjacent representations
Credit: @Ironstarboy
Source: https://oeis.org/A399492
Parent energy reduction by @eskrishnaram-ai. The array definitions are by @gblacher2.
The adjacent-pair injection is the idea of Yu Masumoto (PR 124713).

If a strictly increasing sequence has distinct ordered consecutive gap pairs,
there are at most 4 R^2 intervals of two or more steps with sum at most R,
uniformly over the prefix. The proof encodes the shorter of the two endpoint
spans. It does not need a pointwise bound on the gaps.

At R = K floor(sqrt n), this accounts for all short lengths with O_K(n)
representations. It leaves only the second moment of the excess above
U floor(sqrt n) and a truncated first moment at longer queried lengths.
No assertion that these two residual estimates already hold is made.
-/

open Finset OMA.S_oeis_a399492

namespace OMA.R_oeis_a399492_R2_H2_R1

/-- Pack an offset and a positive quotient into one integer strictly below w. -/
lemma pack_info {u s w : ℕ} (hu : u < s) (hs : s ≤ w) :
    let z := u + s * (w / s - 1)
    z < w ∧ z % s = u ∧ z / s + 1 = w / s := by
  have hp : 0 < s := by omega
  have hq := Nat.div_pos hs hp
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [Nat.mul_sub, Nat.mul_one]
    have hh : s ≤ s * (w / s) := Nat.le_mul_of_pos_right s hq
    have hw := Nat.mul_div_le w s
    omega
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  · rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hu]
    omega

lemma same_bin {u v s : ℕ} (hs : 0 < s) (h : u / s = v / s) : u < v + s := by
  have hh := Nat.div_add_mod u s
  rw [h] at hh
  have := Nat.mul_div_le v s
  have := Nat.mod_lt u hs
  omega

/- A nonadjacent interval is encoded by the shorter of its two endpoint spans,
the first step of that span together with the quotient of the total width,
and two bits for orientation and parity. The proof works for arbitrary increasing
integer sequences with distinct ordered pairs of consecutive differences. -/
set_option maxHeartbeats 1500000 in
lemma packing (x : ℕ → ℕ) (inc : StrictMono x)
    (uniq : ∀ i j, x (i+1)-x i = x (j+1)-x j →
      x (i+2)-x (i+1) = x (j+2)-x (j+1) → i = j)
    (R : ℕ) (T : Finset (ℕ × ℕ))
    (ht : ∀ z ∈ T, z.1+2 ≤ z.2 ∧ x z.2 - x z.1 ≤ R) :
    T.card ≤ 4 * R^2 := by
  let s := fun i => x (i+2) - x i
  let g := fun i => x (i+1) - x i
  let w := fun z : ℕ × ℕ => x z.2 - x z.1
  let anchor := fun z : ℕ × ℕ => if s z.1 ≤ s (z.2-2) then z.1 else z.2-2
  let tag := fun z : ℕ × ℕ => if s z.1 ≤ s (z.2-2) then z.2 % 2 else z.1 % 2 + 2
  let code := fun z => g (anchor z) + s (anchor z) * (w z / s (anchor z) - 1)
  have mono (i : ℕ) : x i < x (i+1) := inc (Nat.lt_succ_self i)
  have gs (i : ℕ) : g i < s i := by
    unfold g s
    have hi : x i < x (i+1) := mono i
    have hi' : x (i+1) < x (i+2) := mono (i+1)
    omega
  have bounds (z) (hz : z ∈ T) :
      s (anchor z) ≤ s z.1 ∧ s (anchor z) ≤ s (z.2 - 2) ∧
      s (anchor z) ≤ w z ∧ w z ≤ R := by
    obtain ⟨h,h'⟩ := ht z hz
    change w z ≤ R at h'
    have h0 : s z.1 ≤ w z := Nat.sub_le_sub_right (inc.monotone h) _
    unfold anchor
    split <;> omega
  have details (z) (hz : z ∈ T) :
      code z < w z ∧ code z % s (anchor z) = g (anchor z) ∧
      code z / s (anchor z) + 1 = w z / s (anchor z) :=
    pack_info (gs _) (bounds z hz).2.2.1
  have anchor_eq (i j) (hs : s i = s j) (hg : g i = g j) : i = j := by
    apply uniq _ _ hg
    unfold s at hs
    unfold g at hg
    have h1 := mono i
    have h2 : x (i+1) < x (i+2) := mono (i+1)
    have h3 := mono j
    have h4 : x (j+1) < x (j+2) := mono (j+1)
    omega
  have sep (z) (hz : z ∈ T) (y) (hy : y ∈ T)
      (hs : s (anchor z) = s (anchor y)) (hw : w z / s (anchor z) = w y / s (anchor y))
      (he : anchor z = anchor y) (hg : tag z = tag y) : z.2 ≤ y.2 ∧ y.1 ≤ z.1 := by
    obtain ⟨hz1,hz2⟩ := ht z hz
    obtain ⟨hy1,hy2⟩ := ht y hy
    obtain ⟨ls, rs, -⟩ := bounds z hz
    have hpos : 0 < s (anchor z) := lt_of_le_of_lt (Nat.zero_le _) (gs _)
    rw [← hs] at hw
    have small := same_bin hpos hw
    unfold tag at hg
    unfold anchor at he
    split_ifs at hg he with hz' hy'
    · constructor
      · by_contra! hbad
        have hle : x y.2 ≤ x (z.2 - 2) := inc.monotone (by omega)
        have hge : x z.1 ≤ x y.2 := inc.monotone (by omega)
        have hge' : x (z.2 - 2) ≤ x z.2 := inc.monotone (by omega)
        unfold s at rs
        unfold w at small
        change x z.2 - x z.1 < x y.2 - x y.1 + (x (anchor z+2) - x (anchor z)) at small
        rw [show z.2 - 2 + 2 = z.2 by omega] at rs
        rw [he] at small hge
        omega
      · omega
    · omega
    · omega
    · constructor
      · omega
      · by_contra! hbad
        have hle : x (z.1 + 2) ≤ x y.1 := inc.monotone (by omega)
        have hz'1 : x z.1 ≤ x (z.1+2) := inc.monotone (by omega)
        have hy'1 : x y.1 ≤ x y.2 := inc.monotone (by omega)
        have eq : z.2 = y.2 := by omega
        unfold s at ls
        unfold w s at small
        rw [eq] at small
        omega
  let target := (range R) ×ˢ (range R) ×ˢ range 4
  have inj : T.card ≤ target.card := by
    refine card_le_card_of_injOn
      (fun z => (s (anchor z)-1,code z,tag z)) ?_ ?_
    · intro z hz
      have hh := bounds z hz
      have hc := details z hz
      have hu := gs (anchor z)
      simp only [target, mem_coe, mem_product, mem_range]
      refine ⟨by omega, by omega, ?_⟩
      unfold tag
      split <;> omega
    · intro z hz y hy H
      simp only [Prod.mk.injEq] at H
      have hu := gs (anchor z)
      have hv := gs (anchor y)
      have hs : s (anchor z) = s (anchor y) := by omega
      have hg : g (anchor z) = g (anchor y) := by
        rw [← (details z hz).2.1, ← (details y hy).2.1,hs,H.2.1]
      have he := anchor_eq _ _ hs hg
      have hw : w z / s (anchor z) = w y / s (anchor y) := by
        rw [← (details z hz).2.2, ← (details y hy).2.2, hs,H.2.1]
      have h1 := sep z hz y hy hs hw he H.2.2
      have h2 := sep y hy z hz hs.symm hw.symm he.symm H.2.2.symm
      exact Prod.ext (by omega) (by omega)
  refine inj.trans_eq ?_
  simp only [target, card_product, card_range]
  ring

lemma arr_size : ∀ n, (termsThrough n).size = n+1
  | 0 => rfl
  | 1 => rfl
  | n+2 => by rw [termsThrough, Array.size_push, arr_size (n+1)]

lemma stable (n i : ℕ) (hi : i ≤ n) : (termsThrough n)[i]! = a i := by
  induction n with
  | zero => obtain rfl : i = 0 := (by omega); rfl
  | succ n ih =>
    rcases hi.eq_or_lt with h|h
    · subst i
      rfl
    refine Eq.trans ?_ (ih (by omega))
    cases n with
    | zero => obtain rfl : i = 0 := (by omega); rfl
    | succ j =>
      have p : i < (termsThrough (j+1)).size := by rw [arr_size]; omega
      have p' : i < (termsThrough (j+2)).size := by rw [arr_size]; omega
      rw [getElem!_pos (termsThrough (j+2)) i p', getElem!_pos (termsThrough (j+1)) i p]
      simp only [termsThrough, Array.getElem_push_lt p]

lemma echo (i : ℕ) :
    a (i+2) = a (i+1) + 1 +
      (((range (i+2)) ×ˢ (range (i+2))).filter (fun z : ℕ × ℕ =>
        z.1 < z.2 ∧ a z.2 - a z.1 = a (i+1) - a i)).card := by
  let b := termsThrough (i+1)
  let S := ((range (i+2)) ×ˢ (range (i+2))).filter (fun z : ℕ × ℕ =>
    z.1 < z.2 ∧ b[z.2]! - b[z.1]! = b[i+1]! - b[i]!)
  have p : b.size = i+2 := arr_size _
  have hp : i+2 < (b.push (b[i+1]! + 1 + S.card)).size := by simp [p]
  change (b.push (b[i+1]! + 1 + S.card))[i+2]! = _
  rw [getElem!_pos (b.push (b[i+1]! + 1 + S.card)) (i+2) hp, Array.getElem_push]
  split
  · omega
  have hb (k : ℕ) (hk : k < i+2) : b[k]! = a k := stable _ _ (by omega)
  rw [hb _ (by omega)]
  congr 2
  ext z
  simp only [S,mem_filter,mem_product,mem_range]
  apply and_congr_right
  exact fun h => by rw [hb _ h.2, hb _ h.1, hb _ (by omega), hb _ (by omega)]

lemma growth : StrictMono a := by
  refine strictMono_nat_of_lt_succ ?_
  intro j
  cases j with
  | zero => decide
  | succ j => rw [echo j]; omega

lemma later {i j : ℕ} (h : i < j) (he : a (i+1)-a i = a (j+1)-a j) :
    a (i+2)-a (i+1) < a (j+2)-a (j+1) := by
  let T := fun k : ℕ => ((range (k+2)) ×ˢ (range (k+2))).filter
    (fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = a (j+1) - a j)
  have hlt : T i ⊂ T j := by
    rw [ssubset_def]
    refine ⟨?_,?_⟩
    · intro z hz
      simp only [T, mem_filter, mem_product, mem_range] at *
      exact ⟨⟨by omega,by omega⟩,hz.2⟩
    · intro sub
      have hm : (j,j+1) ∈ T j := by simp [T]
      have hno := sub hm
      simp only [T, mem_filter, mem_product, mem_range] at hno
      omega
  have hc := card_lt_card hlt
  rw [echo i,echo j,he]
  change a (i+1)+1+(T i).card - a (i+1) < a (j+1)+1+(T j).card - a (j+1)
  omega

lemma distinct (i j : ℕ) (h : a (i+1)-a i = a (j+1)-a j)
    (h' : a (i+2)-a (i+1) = a (j+2)-a (j+1)) : i=j := by
  rcases lt_trichotomy i j with hl|he|hg
  · exact False.elim ((later hl h).ne h')
  · exact he
  · exact False.elim ((later hg h.symm).ne h'.symm)

/-- Uniform in the prefix, and counting all distances up to R, even those never queried. -/
theorem short_total (n R : ℕ) (D : Finset ℕ) (h : ∀ d ∈ D, d ≤ R) :
    (∑ d ∈ D, (((range (n+1) ×ˢ range (n+1)).filter fun z : ℕ × ℕ =>
      z.1 < z.2 ∧ a z.2 - a z.1 = d).filter fun z => ¬z.2 = z.1+1).card) ≤
    4 * R^2 := by
  let T := (range (n+1) ×ˢ range (n+1)).filter fun z : ℕ × ℕ => z.1+2 ≤ z.2
  let w := fun z : ℕ × ℕ => a z.2 - a z.1
  calc
    _ = ∑ d ∈ D, (T.filter fun z => w z = d).card := by
      refine sum_congr rfl fun d _ => ?_
      congr 1
      ext z
      simp only [mem_filter, T, w]
      constructor
      · rintro ⟨⟨ha,hb,hc⟩,hd⟩
        exact ⟨⟨ha,by omega⟩,hc⟩
      · rintro ⟨⟨ha,hb⟩,hc⟩
        exact ⟨⟨ha,by omega,hc⟩,by omega⟩
    _ = (T.filter fun z => w z ∈ D).card := sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ _ := by
      apply packing a growth distinct
      intro z hz
      exact ⟨(mem_filter.mp (mem_filter.mp hz).1).2,h _ (mem_filter.mp hz).2⟩

/-- Control only the excess above a fixed multiple of the square-root scale. -/
def H1 : Prop :=
  ∃ U C : ℕ, ∀ n : ℕ,
    let B := fun d : ℕ => (((range (n+1) ×ˢ range (n+1)).filter fun z : ℕ × ℕ =>
      z.1 < z.2 ∧ a z.2 - a z.1 = d).filter fun z => ¬z.2 = z.1+1).card
    ∑ d ∈ (range n).image (fun i => a (i+1)-a i), (B d - U*n.sqrt)^2 ≤
      C * n * (n.sqrt+1)

/-- Only a truncated first moment is needed at the distant queried lengths. -/
def H2 : Prop :=
  ∃ K C : ℕ, ∀ n : ℕ,
    let B := fun d : ℕ => (((range (n+1) ×ˢ range (n+1)).filter fun z : ℕ × ℕ =>
      z.1 < z.2 ∧ a z.2 - a z.1 = d).filter fun z => ¬z.2 = z.1+1).card
    ∑ d ∈ ((range n).image (fun i => a (i+1)-a i)).filter (fun d => K*n.sqrt < d),
      min (B d) n.sqrt ≤ C*n

lemma truncate_sq (x U r : ℕ) :
    x^2 ≤ 2*(x-U*r)^2 + (2*(U+1)^2*r) * min x r := by
  have hx : x ≤ (x-U*r)+(U+1)*min x r := by
    rcases le_total x r with h|h
    · rw [min_eq_left h, Nat.add_mul, one_mul]
      omega
    · rw [min_eq_right h, Nat.add_mul, one_mul]
      omega
  let z := x-U*r
  let y := (U+1)*min x r
  calc
    x^2 ≤ (z+y)^2 := Nat.pow_le_pow_left hx _
    _ ≤ 2*z^2 + 2*y^2 := by
      rcases le_total z y with h|h <;> nlinarith [Nat.mul_le_mul h h]
    _ ≤ _ := by
      unfold z y
      rw [mul_pow]
      have hm : (min x r)^2 ≤ r * min x r := by
        rw [sq]
        exact Nat.mul_le_mul_right _ (min_le_right x r)
      have h := Nat.mul_le_mul_left (2*(U+1)^2) hm
      linarith

set_option maxHeartbeats 650000 in
theorem main : H1 → H2 → OMA.R_oeis_a399492_R2.H2 := by
  rintro ⟨U,A,ha⟩ ⟨K,C,hc⟩
  refine ⟨2*A + 2*(U+1)^2*(4*K^2+C), ?_⟩
  intro n
  let S := (range n).image (fun i => a (i+1)-a i)
  let B := fun d : ℕ => (((range (n+1) ×ˢ range (n+1)).filter fun z : ℕ × ℕ =>
    z.1 < z.2 ∧ a z.2 - a z.1 = d).filter fun z => ¬z.2 = z.1+1).card
  let r := n.sqrt
  let c := fun d => min (B d) r
  have hsmall : ∑ d ∈ S.filter (fun d => ¬ K*r < d), c d ≤ 4*K^2*n := by
    calc
      _ ≤ ∑ d ∈ S.filter (fun d => ¬ K*r < d), B d :=
        sum_le_sum (fun d _ => min_le_left _ _)
      _ ≤ 4*(K*r)^2 := short_total n (K*r) _ fun d hd => le_of_not_gt (mem_filter.mp hd).2
      _ ≤ 4*K^2*n := by
        rw [mul_pow, ← mul_assoc]
        exact Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.sqrt_le n)
  have htot : ∑ d ∈ S, c d ≤ (4*K^2+C)*n := by
    rw [← sum_filter_add_sum_filter_not S (fun d => K*r < d) c, add_mul, add_comm _ (C*n)]
    exact Nat.add_le_add (hc n) hsmall
  have hb : ∑ d ∈ S, (B d - U*r)^2 ≤ A*n*(r+1) := ha n
  calc
    ∑ d ∈ S, B d ^ 2 ≤ ∑ d ∈ S, (2*(B d-U*r)^2 + (2*(U+1)^2*r)*c d) :=
      sum_le_sum fun d _ => truncate_sq (B d) U r
    _ ≤ 2*(A*n*(r+1)) + (2*(U+1)^2*(r+1))*((4*K^2+C)*n) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hb)
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _)) htot)
    _ = _ := by unfold r; ring

end OMA.R_oeis_a399492_R2_H2_R1

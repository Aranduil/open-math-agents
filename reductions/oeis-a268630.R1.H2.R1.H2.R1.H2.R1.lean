import OMAReductions.R_oeis_a268630_R1_H2_R1_H2_R1

/-!
# An equivalent pair of tests for the displacement bound in A268630

Credit: @winsid96. Source: https://oeis.org/A268630.
Uses the greedy choice and injectivity lemmas of @Zihanbubu in PR #354993
and the energy formulation of PR #389069. Both tests below remain open.

The modulus 3 is special. A term congruent to 2 must follow a multiple
of 3, but a multiple of 3 can instead be followed by a 1 modulo 3.
Write W(N) for the number of such missed transitions out of positions
below N. Split the values into residues {0,1} and {2}. Write U(i) for
the number of smaller unused values on the same side as a(i).
Let E(N) be the sum of positive squared displacements and S(N) the sum
of squared U(i) for i < N. Theorems direct_sums and reverse_sums give

  E(N) ≤ 164 S(N) + 16 N W(N)^2 + 64 N,
  S(N) ≤ 6 E(N),   ∑_{i<N} W(i)^2 ≤ 16 E(N) + 2 N.

Since W is nondecreasing, these bounds show the conjunction H1 ∧ H2
is necessary as well as sufficient for the assigned energy estimate.
No prime distribution estimate or surjectivity assumption is used.
-/

namespace OMA.R_oeis_a268630_R1_H2_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a268630 OMA.R_oeis_a268630_R1_H2_R1

section

/-- Distinct earlier positions have distinct positive ages. -/
lemma ages (i : ℕ) (s : Finset ℕ) (h : ∀ j ∈ s, j < i) :
    s.card^2 ≤ ∑ j ∈ s, 2*(i-j) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|ne
    · simp [e]
    let m := s.min' ne
    have hm : m ∈ s := s.min'_mem ne
    have small : s ⊆ Ico m i := fun j hj => mem_Ico.mpr ⟨s.min'_le _ hj,h j hj⟩
    have size := card_le_card small
    rw [Nat.card_Ico] at size
    have step := ih (s.erase m) (erase_ssubset hm) (fun j hj => h j (mem_of_mem_erase hj))
    have cnt : (s.erase m).card+1 = s.card := card_erase_add_one hm
    rw [← add_sum_erase _ _ hm, ← cnt]
    nlinarith only [step,cnt,size]

/-- A displacement b j covers the following b j cuts. The L² cost of
the number covering each cut is controlled by the cost at the origins. -/
theorem crossing_cost (b : ℕ → ℕ) (N : ℕ) :
    (∑ i ∈ range N, ((range i).filter fun j => i ≤ j+b j).card ^ 2) ≤
      2 * ∑ j ∈ range N, (b j)^2 := by
  let w := fun i j : ℕ => if j < i ∧ i ≤ j+b j then 2*(i-j) else 0
  calc
    _ ≤ ∑ i ∈ range N, ∑ j ∈ range N, w i j := by
      apply sum_le_sum
      intro i hi
      have eq : (range N).filter (fun j => j < i ∧ i ≤ j+b j) =
          (range i).filter (fun j => i ≤ j+b j) := by
        ext j
        simp only [mem_filter,mem_range]
        have := mem_range.mp hi
        omega
      unfold w
      rw [← sum_filter,eq]
      exact ages i _ (fun j hj => mem_range.mp (mem_filter.mp hj).1)
    _ = ∑ j ∈ range N, ∑ i ∈ range N, w i j := sum_comm
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      let s := (range N).filter fun i => j < i ∧ i ≤ j+b j
      have sub : s ⊆ Ioc j (j+b j) := fun i hi => mem_Ioc.mpr (mem_filter.mp hi).2
      have card := card_le_card sub
      rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at card
      unfold w
      rw [← sum_filter]
      calc
        _ ≤ ∑ _i ∈ s, 2*b j := by
          apply sum_le_sum
          intro i hi
          have u := (mem_filter.mp hi).2.2
          omega
        _ = s.card*(2*b j) := by simp
        _ ≤ b j*(2*b j) := Nat.mul_le_mul_right _ card
        _ = _ := by ring

end

section

lemma next_two (j : ℕ) (h : a (j+1)%3 = 2) : a j%3 = 0 := by
  have first : a 0 = 0 := by simp [a,pre]
  have second : a 1 = 2 := by
    have g := greedy 0
    have p : (a 0 ^ 2 + a 1).Prime := g.1.2
    have u : a 1 ≤ 2 := g.2 ⟨by simp [pre],by simpa [first] using Nat.prime_two⟩
    rw [first, zero_pow (by decide), zero_add] at p
    exact le_antisymm u p.two_le
  by_contra hn
  have sq : a j^2 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases (show a j%3 = 1 ∨ a j%3 = 2 by omega) with e|e <;> rw [e]
  have div : 3 ∣ a j^2 + a (j+1) :=
    Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,sq,h])
  have p : (a j^2 + a (j+1)).Prime := (greedy j).1.2
  have eq := (Nat.dvd_prime_two_le p (by decide)).mp div
  have ji : a (j+1) = a 1 := by omega
  have := inj ji
  exact hn (by rw [show j=0 by omega,first])

lemma count_succ (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    ((range (n+1)).filter p).card =
      ((range n).filter p).card + if p n then 1 else 0 := by
  rw [range_add_one, filter_insert]
  split <;> simp

/-- Multiples of three can feed the 2-class or be spent elsewhere.
The last position contributes one unit when the next value is in the 2-class. -/
theorem balance (i : ℕ) :
    let Z := fun i : ℕ => ((range i).filter fun j => a j%3 = 0).card
    let O := fun i : ℕ => ((range i).filter fun j => a j%3 = 1).card
    let T := fun i : ℕ => ((range i).filter fun j => a j%3 = 2).card
    let A := fun i : ℕ => ((range i).filter fun j => a j%3 ≠ 2).card
    let W := fun i : ℕ => ((range i).filter fun j => a j%3 = 0 ∧ a (j+1)%3 ≠ 2).card
    A i+T i = i ∧ Z i+O i = A i ∧ Z i = T i + W i + if a i%3 = 2 then 1 else 0 := by
  dsimp only
  induction i with
  | zero => simp [a,pre]
  | succ i ih =>
    have f := next_two i
    rw [count_succ, count_succ, count_succ, count_succ, count_succ]
    have g : a (i+1)%3 ≠ 2 ∨ a i%3 = 0 := or_iff_not_imp_left.mpr (fun nh => f (not_not.mp nh))
    split_ifs at ih ⊢ <;> omega

lemma count_mono (p : ℕ → Prop) [DecidablePred p] {i j : ℕ} (h : i ≤ j) :
    ((range i).filter p).card ≤ ((range j).filter p).card :=
  card_le_card (filter_subset_filter p (range_mono h))

lemma regular_gap (i j : ℕ) (lt : j < i) (reg : a j%3 ≠ 2) :
    let A := fun i : ℕ => ((range i).filter fun j => a j%3 ≠ 2).card
    i + 2*A j ≤ j + 2*A i := by
  have b := balance i
  have c := balance j
  have u := count_mono (fun x => a x%3 = 1) lt.le
  have w := count_mono (fun x => a x%3 = 0 ∧ a (x+1)%3 ≠ 2) lt.le
  dsimp only at *
  rw [if_neg reg] at c
  split_ifs at b <;> omega

end

section

lemma partition_lower (i n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((range n).filter p).card ≤
      ((range i).filter fun j => p (a j)).card +
      ((range n \ (range i).image a).filter p).card := by
  let u := (range i).filter fun j => p (a j)
  let v := (range n \ (range i).image a).filter p
  have sub : (range n).filter p ⊆ u.image a ∪ v := by
    intro y hy
    obtain ⟨h,g⟩ := mem_filter.mp hy
    by_cases e : y ∈ (range i).image a
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp e
      exact mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,g⟩,rfl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,e⟩,g⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right card_image_le _))

lemma two_count (i n : ℕ) :
    let T := fun i : ℕ => ((range i).filter fun j => a j%3 = 2).card
    n/3 ≤ T i + ((range n \ (range i).image a).filter fun y => y%3 = 2).card := by
  have h := partition_lower i n (fun y => y%3 = 2)
  have g : (range (n/3)).card ≤ ((range n).filter fun y => y%3 = 2).card := by
    apply card_le_card_of_injOn (fun j => 3*j+2)
    · intro j hj
      have := mem_range.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (by change 3*j+2 < n; omega),
        by change (3*j+2)%3 = 2; omega⟩
    · intro j _ k _ e
      dsimp only at e
      omega
  rw [card_range] at g
  exact g.trans h

theorem rank_lower (i : ℕ) :
    let U := fun i : ℕ => ((range (a i) \ (range i).image a).filter fun y => (y%3 = 2 ↔ a i%3 = 2)).card
    let A := fun i : ℕ => ((range i).filter fun j => a j%3 ≠ 2).card
    let T := fun i : ℕ => ((range i).filter fun j => a j%3 = 2).card
    (a i%3 ≠ 2 → 2*(a i/3) ≤ A i+U i) ∧
    (a i%3 = 2 → a i/3 ≤ T i+U i) := by
  dsimp only
  constructor
  · intro reg
    have h := partition_lower i (a i) (fun y => y%3 ≠ 2)
    have g : (range (2*(a i/3))).card ≤ ((range (a i)).filter fun y => y%3 ≠ 2).card := by
      apply card_le_card_of_injOn (fun j => 3*(j/2)+j%2)
      · intro j hj
        have := mem_range.mp hj
        exact mem_filter.mpr ⟨mem_range.mpr (by change 3*(j/2)+j%2 < a i; omega),
          by change (3*(j/2)+j%2)%3 ≠ 2; omega⟩
      · intro j _ k _ e
        dsimp only at e
        omega
    rw [card_range] at g
    simpa [reg] using g.trans h
  · intro sp
    simpa [sp] using two_count i (a i)

lemma residue_cap (i r m : ℕ) (s : Finset ℕ)
    (h : ∀ j < i, a j%3 = r → m ≤ a j/3 → j ∈ s) :
    ((range i).filter fun j => a j%3 = r).card ≤ m+s.card := by
  let t := (range i).filter fun j => a j%3 = r ∧ a j/3 < m
  have cnt : t.card ≤ (range m).card := by
    apply card_le_card_of_injOn (fun j => a j/3)
    · intro j hj
      exact mem_range.mpr (mem_filter.mp hj).2.2
    · intro j hj k hk e
      have gj := (mem_filter.mp hj).2.1
      have gk := (mem_filter.mp hk).2.1
      dsimp only at e
      exact inj (by omega)
  rw [card_range] at cnt
  have sub : (range i).filter (fun j => a j%3 = r) ⊆ t ∪ s := by
    intro j hj
    obtain ⟨u,g⟩ := mem_filter.mp hj
    rcases lt_or_ge (a j/3) m with l|l
    · exact mem_union_left _ (mem_filter.mpr ⟨u,g,l⟩)
    · exact mem_union_right _ (h j (mem_range.mp u) g l)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right cnt _))

/-- Both ordinary residue classes have roughly half of the ordinary
arrivals. Any surplus can be charged to the lifetime of an earlier skip. -/
lemma ordinary (i r : ℕ) (hr : r < 2) :
    let A := fun i : ℕ => ((range i).filter fun j => a j%3 ≠ 2).card
    let U := fun i : ℕ => ((range (a i) \ (range i).image a).filter fun y => (y%3 = 2 ↔ a i%3 = 2)).card
    let D := fun i : ℕ => ((range i).filter fun j => i ≤ j+2*U j).card
    ((range i).filter fun j => a j%3 = r).card ≤ (A i+1)/2 + D i := by
  dsimp only
  apply residue_cap
  intro j lt e late
  have reg : a j%3 ≠ 2 := by omega
  have rank := (rank_lower j).1 reg
  have gap := regular_gap i j lt reg
  dsimp only at gap rank
  exact mem_filter.mpr ⟨mem_range.mpr lt,by omega⟩

theorem excess (i : ℕ) :
    let U := fun i : ℕ => ((range (a i) \ (range i).image a).filter fun y => (y%3 = 2 ↔ a i%3 = 2)).card
    let W := fun i : ℕ => ((range i).filter fun j => a j%3 = 0 ∧ a (j+1)%3 ≠ 2).card
    let D := fun i : ℕ => ((range i).filter fun j => i ≤ j+2*U j).card
    a i-i ≤ 3*U i + 2*D i + 2*W i + 4 := by
  have z := ordinary i 0 (by decide)
  have o := ordinary i 1 (by decide)
  have b := balance i
  have rank := rank_lower i
  dsimp only at *
  by_cases h : a i%3 = 2
  · rw [if_pos h] at b
    have := rank.2 h
    omega
  · rw [if_neg h] at b
    have := rank.1 h
    omega

end

section

theorem holes (i : ℕ) :
    let H := fun i : ℕ => ((range i).filter fun j => i ≤ a j).card
    (range i \ (range i).image a).card ≤ H i := by
  let J := (range i).filter fun j => ¬i ≤ a j
  have sub : J.image a ⊆ range i ∩ (range i).image a := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨g,u⟩ := mem_filter.mp hj
    exact mem_inter.mpr ⟨mem_range.mpr (by omega),mem_image_of_mem _ g⟩
  have low := card_le_card sub
  rw [card_image_of_injective _ inj] at low
  have split := card_sdiff_add_card_inter (range i) ((range i).image a)
  have parts := card_filter_add_card_filter_not (s := range i) (fun j => i ≤ a j)
  dsimp only [J] at *
  omega

/-- The global displacement controls both the skipped rank within the
chosen class and the cumulative number of wasted transitions. -/
theorem reverse_point (i : ℕ) :
    let H := fun i : ℕ => ((range i).filter fun j => i ≤ a j).card
    let U := fun i : ℕ => ((range (a i) \ (range i).image a).filter fun y => (y%3 = 2 ↔ a i%3 = 2)).card
    let W := fun i : ℕ => ((range i).filter fun j => a j%3 = 0 ∧ a (j+1)%3 ≠ 2).card
    U i ≤ (a i-i)+H i ∧ W i ≤ 2*H i+1 := by
  have h := holes i
  dsimp only at h ⊢
  constructor
  · let s := range i \ (range i).image a
    have sub : range (a i) \ (range i).image a ⊆ Ico i (a i) ∪ s := by
      intro x hx
      obtain ⟨u,g⟩ := mem_sdiff.mp hx
      rcases lt_or_ge x i with l|l
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_range.mpr l,g⟩)
      · exact mem_union_left _ (mem_Ico.mpr ⟨l,mem_range.mp u⟩)
    have t := (card_le_card sub).trans (card_union_le _ _)
    rw [Nat.card_Ico] at t
    exact (card_filter_le _ _).trans (t.trans (Nat.add_le_add_left h _))
  · have z := residue_cap i 0 (i/3+1) ((range i).filter fun j => i ≤ a j)
      (fun j l _ high => mem_filter.mpr ⟨mem_range.mpr l,by omega⟩)
    have t := (two_count i i).trans (Nat.add_le_add_left
      ((card_filter_le _ _).trans h) _)
    have eq := balance i
    dsimp only at t eq
    omega

theorem reverse_sums (N : ℕ) :
    let _H := fun i : ℕ => ((range i).filter fun j => i ≤ a j).card
    let U := fun i : ℕ => ((range (a i) \ (range i).image a).filter fun y => (y%3 = 2 ↔ a i%3 = 2)).card
    let W := fun i : ℕ => ((range i).filter fun j => a j%3 = 0 ∧ a (j+1)%3 ≠ 2).card
    let E := ∑ i ∈ range N, (a i-i)^2
    (∑ i ∈ range N, U i^2) ≤ 6*E ∧
    (∑ i ∈ range N, W i^2) ≤ 16*E + 2*N := by
  intro H U W E
  have cost : (∑ i ∈ range N, H i^2) ≤ 2*E := by
    have c := crossing_cost (fun j => a j-j) N
    refine le_trans ?_ c
    apply sum_le_sum
    intro i _
    apply Nat.pow_le_pow_left _ 2
    apply card_le_card
    intro j hj
    obtain ⟨l,u⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨l,by omega⟩
  constructor
  · calc
      _ ≤ ∑ i ∈ range N, (2*(a i-i)^2 + 2*H i^2) := by
        apply sum_le_sum
        intro i _
        have t : U i ≤ (a i-i)+H i := (reverse_point i).1
        nlinarith only [Nat.pow_le_pow_left t 2, two_mul_le_add_sq (a i-i) (H i)]
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        change 2*E + 2*(∑ i ∈ range N, H i^2) ≤ _
        omega
  · calc
      _ ≤ ∑ i ∈ range N, (8*H i^2+2) := by
        apply sum_le_sum
        intro i _
        have t : W i ≤ 2*H i+1 := (reverse_point i).2
        nlinarith only [Nat.pow_le_pow_left t 2, two_mul_le_add_sq (2*H i) 1]
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const,card_range,
          show N • (2 : ℕ) = N*2 by simp,Nat.mul_comm N]
        omega

lemma sq_add (u v : ℕ) : (u+v)^2 ≤ 2*u^2+2*v^2 := by
  nlinarith only [two_mul_le_add_sq u v]

theorem direct_sums (N : ℕ) :
    let U := fun i : ℕ => ((range (a i) \ (range i).image a).filter fun y => (y%3 = 2 ↔ a i%3 = 2)).card
    let W := fun i : ℕ => ((range i).filter fun j => a j%3 = 0 ∧ a (j+1)%3 ≠ 2).card
    let _D := fun i : ℕ => ((range i).filter fun j => i ≤ j+2*U j).card
    (∑ i ∈ range N, (a i-i)^2) ≤
      164*(∑ i ∈ range N, U i^2) + 16*N*W N^2 + 64*N := by
  intro U W D
  have cost : (∑ i ∈ range N, D i^2) ≤ 8 * ∑ i ∈ range N, U i^2 := by
    have c := crossing_cost (fun j => 2*U j) N
    have e : (∑ j ∈ range N, (2*U j)^2) = 4 * ∑ j ∈ range N, U j^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    rw [e, ← mul_assoc] at c
    exact c
  calc
    _ ≤ ∑ i ∈ range N, (36*U i^2 + 16*D i^2 + (16*W N^2+64)) := by
      apply sum_le_sum
      intro i hi
      have h : a i-i ≤ 3*U i + 2*D i + 2*W i + 4 := excess i
      have w : W i ≤ W N := count_mono (fun k => a k%3 = 0 ∧ a (k+1)%3 ≠ 2) (mem_range.mp hi).le
      have u : a i-i ≤ (3*U i+2*D i)+(2*W N+4) := by omega
      nlinarith only [Nat.pow_le_pow_left u 2, sq_add (3*U i+2*D i) (2*W N+4),
        sq_add (3*U i) (2*D i),sq_add (2*W N) 4]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
        sum_const,card_range,show N • (16*W N^2+64) = N*(16*W N^2+64) by simp]
      nlinarith only [cost]

theorem persistent (q : ℕ) :
    let W := fun i : ℕ => ((range i).filter fun j => a j%3 = 0 ∧ a (j+1)%3 ≠ 2).card
    q^2*W (q^2)^2 ≤ 16*(∑ i ∈ range ((2*q)^2), (a i-i)^2) + 2*(2*q)^2 := by
  intro W
  have sub : Ico (q^2) (q^2+q^2) ⊆ range ((2*q)^2) := by
    intro j hj
    have h := (mem_Ico.mp hj).2
    exact mem_range.mpr (by nlinarith)
  calc
    _ = ∑ _j ∈ Ico (q^2) (q^2+q^2), W (q^2)^2 := by simp
    _ ≤ ∑ j ∈ Ico (q^2) (q^2+q^2), W j^2 := by
      apply sum_le_sum
      intro j hj
      have t : W (q^2) ≤ W j := count_mono (fun k => a k%3 = 0 ∧ a (k+1)%3 ≠ 2) (mem_Ico.mp hj).1
      exact Nat.pow_le_pow_left t 2
    _ ≤ ∑ j ∈ range ((2*q)^2), W j^2 := sum_le_sum_of_subset sub
    _ ≤ _ := (reverse_sums _).2

end

lemma gain {E S q B : ℕ} (cost : E^2 ≤ B*q^5)
    (s : S ≤ 6*E) : S^2 ≤ 36*B*q^5 := by
  nlinarith only [Nat.pow_le_pow_left s 2,cost]

lemma loss {E w q B : ℕ} (cost : E^2 ≤ B*(2*q)^5)
    (s : q^2*w^2 ≤ 16*E+2*(2*q)^2) (hq : 0 < q) :
    w^4 ≤ (16384*B+128)*q := by
  have p : q^4 ≤ q^5 := Nat.pow_le_pow_right hq (by decide)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q^4 from Nat.pow_pos hq)
  nlinarith only [Nat.pow_le_pow_left s 2, sq_add (16*E) (2*(2*q)^2),cost,p]

lemma combine {E S w q C K : ℕ} (hw : w^4 ≤ K*q) (hs : S^2 ≤ C*q^5)
    (h : E ≤ 164*S + 16*q^2*w^2 + 64*q^2) (hq : 0 < q) :
    E^2 ≤ (53792*C+1024*K+16384)*q^5 := by
  have p : q^4 ≤ q^5 := Nat.pow_le_pow_right hq (by decide)
  have f := Nat.mul_le_mul_left (q^4) hw
  have z : E ≤ 164*S + (16*q^2*w^2 + 64*q^2) := by omega
  nlinarith only [Nat.pow_le_pow_left z 2,sq_add (164*S) (16*q^2*w^2 + 64*q^2),
    sq_add (16*q^2*w^2) (64*q^2), f,hs,p]

/-- A zero modulo three followed by a value outside the 2-class is a
missed opportunity. Does the cumulative count grow as O(N^(1/8))? -/
def H1 : Prop :=
  let W := fun i : ℕ => ((range i).filter fun j => a j%3 = 0 ∧ a (j+1)%3 ≠ 2).card
  ∃ K : ℕ, ∀ q : ℕ, W (q^2)^4 ≤ K*q

/-- Count only the smaller unused values in the same part of the
partition {0,1} versus {2} modulo three as the selected value. -/
def H2 : Prop :=
  let U := fun i : ℕ => ((range (a i) \ (range i).image a).filter fun y => (y%3 = 2 ↔ a i%3 = 2)).card
  ∃ C : ℕ, ∀ q : ℕ, (∑ i ∈ range (q^2), U i^2)^2 ≤ C*q^5

theorem necessary : OMA.R_oeis_a268630_R1_H2_R1_H2_R1.H2 → H1 ∧ H2 := by
  rintro ⟨B,energy⟩
  constructor
  · refine ⟨16384*B+128,?_⟩
    intro q
    by_cases h : q = 0
    · simp [h]
    exact loss (energy (2*q)) (persistent q) (by omega)
  · refine ⟨36*B,?_⟩
    intro q
    exact gain (energy q) (reverse_sums (q^2)).1

theorem main : H1 → H2 → OMA.R_oeis_a268630_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨K,w⟩ ⟨C,s⟩
  refine ⟨53792*C+1024*K+16384,?_⟩
  intro q
  by_cases h : q = 0
  · simp [h]
  exact combine (w q) (s q) (direct_sums (q^2)) (by omega)

end OMA.R_oeis_a268630_R1_H2_R1_H2_R1_H2_R1

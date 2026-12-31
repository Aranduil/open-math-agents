import OMAStatements.S_oeis_a359799

-- Reduction oeis-a359799.R2 of Scott R. Shannon's greedy sequence
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A359799. Lean statement by @MBMMurad.
-- The prefix, minimum and injectivity lemmas and the argument with small
-- successors use @Zihanbubu's R1, https://github.com/lefttosolve2/open-math-agents/pull/338875.
-- See @alinamuliak's notes on the larger endpoint of an earlier blocking
-- gap and @wzwzwz9394's notes on equal adjacent residues.

namespace OMA.R_oeis_a359799_R2
open Finset OMA.S_oeis_a359799
open scoped Classical
noncomputable section

-- Outside a set of density zero, values stay between i/4 and 4i.
def H1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    k * #{i ∈ Icc 1 N | 4*a i < i ∨ 4*i < a i} ≤ N

-- At each height, positive upper density persists upon restricting to
-- arrivals whose incoming difference is divisible by a fixed prime.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ t : ℕ, 50 ≤ t → t < 400 →
    (∀ k : ℕ, ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
      k * #{i ∈ Icc 2 N | t*N < 100*a i ∧ p ∣ Nat.dist (a i) (a (i-1))} ≤ N) →
    ∀ k : ℕ, ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
      k * #{i ∈ Icc 2 N | t*N < 100*a i} ≤ N

-- Greedy construction and injectivity from @Zihanbubu, PR 338875.
lemma append_a (n : ℕ) : pre (n+1) = pre n ++ [a (n+1)] := by
  match n with
  | 0 | 1 => rfl
  | k+2 =>
    unfold a
    rw [pre]
    simp only [List.getLastD_concat]

lemma entries (i n : ℕ) (hi : 0 < i) (hn : i ≤ n) : a i ∈ pre n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [append_a, List.mem_append, List.mem_singleton]
    by_cases he : i = n+1
    · exact Or.inr (congrArg a he)
    exact Or.inl (ih (by omega))

lemma index_of_entry (m n : ℕ) (h : m ∈ pre n) : ∃ i, 0 < i ∧ a i = m := by
  induction n with
  | zero => simp [pre] at h
  | succ n ih =>
    rw [append_a, List.mem_append, List.mem_singleton] at h
    exact h.elim ih fun hm => ⟨n+1,Nat.succ_pos _,hm.symm⟩

lemma next_eq (n : ℕ) :
    a (n+3) = sInf {m | 0 < m ∧ m ∉ pre (n+2) ∧
      1 < Nat.gcd m (Nat.dist (a (n+2)) (a (n+1))) ∧
      Nat.dist m (a (n+2)) ∉ diffs (pre (n+2)) ∧ Nat.dist m (a (n+2)) ≠ 1} := by
  have e : (pre (n+2)).dropLast = pre (n+1) := by
    rw [append_a (n+1), List.dropLast_concat]
  unfold a
  rw [pre]
  simp only [List.getLastD_concat,e]

lemma step (n : ℕ) :
    0 < a (n+2) ∧ a (n+2) ∉ pre (n+1) ∧ 1 < Nat.dist (a (n+2)) (a (n+1)) := by
  induction n with
  | zero =>
    change 0 < 3 ∧ (3 : ℕ) ∉ [1] ∧ 1 < Nat.dist 3 1
    decide
  | succ n ih =>
    let x := a (n+2)
    let g := Nat.dist x (a (n+1))
    let l := pre (n+2)
    let S := {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m g ∧
      Nat.dist m x ∉ diffs l ∧ Nat.dist m x ≠ 1}
    have hg : 1 < g := ih.2.2
    let T := l.sum + (diffs l).sum + x + 2
    let y := T * g
    have hy : l.sum + (diffs l).sum + x + 2 ≤ y :=
      Nat.le_mul_of_pos_right _ (by omega : 0 < g)
    have hxy : Nat.dist y x = y - x := by
      rw [Nat.dist_comm,Nat.dist_eq_sub_of_le (by omega : x ≤ y)]
    have hS : S.Nonempty := by
      refine ⟨y,by omega,fun h => ?_,?_,fun h => ?_,by omega⟩
      · have := List.le_sum_of_mem h
        omega
      · exact lt_of_lt_of_le hg (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
          (Nat.dvd_gcd (dvd_mul_left _ _) (dvd_refl _)))
      · have := List.le_sum_of_mem h
        omega
    have mem : a (n+3) ∈ S := by rw [next_eq]; exact Nat.sInf_mem hS
    obtain ⟨pos,fresh,_,_,one⟩ := mem
    have ne : a (n+3) ≠ x := fun he => fresh (he.symm ▸ entries (n+2) (n+2) (by omega) le_rfl)
    have nz : Nat.dist (a (n+3)) x ≠ 0 := by
      intro e
      unfold Nat.dist at e
      omega
    change 0 < a (n+3) ∧ a (n+3) ∉ l ∧ 1 < Nat.dist (a (n+3)) x
    exact ⟨pos,fresh,by omega⟩

lemma fresh (i : ℕ) (hi : 0 < i) : 0 < a i ∧ a i ∉ pre (i-1) := by
  match i with
  | 1 => change 0 < 1 ∧ (1 : ℕ) ∉ []; decide
  | n+2 => exact ⟨(step n).1,(step n).2.1⟩

lemma inj : Set.InjOn a {n | 0 < n} := by
  intro i hi j hj he
  change 0 < i at hi
  change 0 < j at hj
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((fresh j hj).2 (he ▸ entries i (j-1) hi (by omega)))
  · exact h
  · exact False.elim ((fresh i hi).2 (he.symm ▸ entries j (i-1) hj (by omega)))

lemma earlier (n d : ℕ) (hd : d ∈ diffs (pre n)) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ d = Nat.dist (a j) (a (j-1)) := by
  have extend (l : List ℕ) (x y : ℕ) :
      diffs ((l ++ [x]) ++ [y]) = diffs (l ++ [x]) ++ [Nat.dist y x] := by
    induction l with
    | nil =>
      change [Nat.dist x y] = [Nat.dist y x]
      rw [Nat.dist_comm x y]
    | cons u l ih =>
      cases l with
      | nil =>
        change [Nat.dist u x, Nat.dist x y] = [Nat.dist u x, Nat.dist y x]
        rw [Nat.dist_comm x y]
      | cons v l => exact congrArg (List.cons (Nat.dist u v)) ih
  induction n with
  | zero => simp [pre, OMA.S_oeis_a359799.diffs] at hd
  | succ n ih =>
    cases n with
    | zero => simp [pre, OMA.S_oeis_a359799.diffs] at hd
    | succ n =>
      rw [append_a (n+1), append_a n, extend, List.mem_append, List.mem_singleton,
        ← append_a n] at hd
      rcases hd with h | h
      · obtain ⟨j, hj, hjn, e⟩ := ih h
        exact ⟨j, hj, by omega, e⟩
      · exact ⟨n+2, by omega, le_rfl, h⟩

-- A missing m would turn each sufficiently high compatible arrival
-- into a distinct old gap, unless its successor is at most m. A gap
-- of this size has an exceptional endpoint or an even higher endpoint.
lemma compare_counts (m p t N : ℕ) (hm : 0 < m)
    (miss : ¬ ∃ i : ℕ, 0 < i ∧ a i = m) (hp : p.Prime) (dvd : p ∣ m)
    (lo : 50 ≤ t) (large : 1000*(m+1) ≤ N) :
    #{i ∈ Icc 2 N | t*N < 100*a i ∧ p ∣ Nat.dist (a i) (a (i-1))} ≤
      2 * (#{i ∈ Icc 1 N | 4*a i < i ∨ 4*i < a i} +
        #{i ∈ Icc 2 N | (t+1)*N < 100*a i}) + m := by
  let F := {i ∈ Icc 2 N | t*N < 100*a i ∧ p ∣ Nat.dist (a i) (a (i-1))}
  let B := {i ∈ Icc 1 N | 4*a i < i ∨ 4*i < a i}
  let E := {i ∈ Icc 2 N | (t+1)*N < 100*a i}
  let U := B ∪ E
  let T := F.filter fun i => m < a (i+1)
  have base : 50*N ≤ t*N := Nat.mul_le_mul_right _ lo
  have next : (F \ T).card ≤ m := by
    have h : (F \ T).card ≤ (Icc 1 m).card := by
      apply card_le_card_of_injOn (fun i => a (i+1))
      · intro i hi
        obtain ⟨fi, out⟩ := mem_sdiff.mp hi
        exact mem_Icc.mpr ⟨(fresh (i+1) (by omega)).1,
          le_of_not_gt fun gt => out (mem_filter.mpr ⟨fi,gt⟩)⟩
      · intro i _ j _ eq
        exact Nat.succ.inj (inj (Nat.succ_pos i) (Nat.succ_pos j) eq)
    rw [Nat.card_Icc] at h
    omega
  have regular (j : ℕ) (hj : 1 ≤ j) (nj : j ≤ N) (out : j ∉ U) :
      j ≤ 4*a j ∧ a j ≤ 4*j ∧ 100*a j ≤ t*N+N := by
    have b : j ∉ B := fun hb => out (mem_union_left _ hb)
    have e : j ∉ E := fun he => out (mem_union_right _ he)
    have both : ¬(4*a j < j ∨ 4*j < a j) :=
      fun bad => b (mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,nj⟩,bad⟩)
    by_cases two : 2 ≤ j
    · have low : 100*a j ≤ (t+1)*N :=
        le_of_not_gt fun gt => e (mem_filter.mpr ⟨mem_Icc.mpr ⟨two,nj⟩,gt⟩)
      rw [Nat.add_mul, Nat.one_mul] at low
      omega
    omega
  let left := fun j => Nat.dist (a j) (a (j-1))
  let right := fun j => Nat.dist (a (j+1)) (a j)
  have gap (i : ℕ) (hi : i ∈ T) :
      a i - m ∈ U.image left ∪ U.image right := by
    obtain ⟨fi, big⟩ := mem_filter.mp hi
    obtain ⟨inN, high, dp⟩ := mem_filter.mp fi
    obtain ⟨two, below⟩ := mem_Icc.mp inN
    have blocked : a i - m ∈ diffs (pre i) := by
      by_contra free
      have vacant : m ∉ pre i := fun h => miss (index_of_entry m i h)
      have g := lt_of_lt_of_le hp.one_lt
        (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd dvd dp))
      apply big.not_ge
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' two
      rw [next_eq]
      apply Nat.sInf_le
      refine ⟨hm,vacant,g,?_,?_⟩
      · rwa [Nat.dist_eq_sub_of_le (by omega : m ≤ a (r+2))]
      · rw [Nat.dist_eq_sub_of_le (by omega : m ≤ a (r+2))]
        omega
    obtain ⟨j,hj,ji,h⟩ := earlier i _ blocked
    by_cases uj : j ∈ U
    · exact mem_union_left _ (mem_image.mpr ⟨j,uj,h.symm⟩)
    by_cases uk : j-1 ∈ U
    · refine mem_union_right _ (mem_image.mpr ⟨j-1,uk,?_⟩)
      unfold right
      rw [show j-1+1=j by omega,h]
    have one := regular j (by omega) (by omega) uj
    have other := regular (j-1) (by omega) (by omega) uk
    unfold Nat.dist at h
    omega
  have cost : T.card ≤ 2 * (B.card + E.card) := by
    calc
      T.card ≤ (U.image left ∪ U.image right).card := by
        apply card_le_card_of_injOn (fun i => a i - m) gap
        intro i hi j hj eq
        change a i - m = a j - m at eq
        obtain ⟨fi, _⟩ := mem_filter.mp hi
        obtain ⟨fj, _⟩ := mem_filter.mp hj
        obtain ⟨xi, si, _⟩ := mem_filter.mp fi
        obtain ⟨xj, sj, _⟩ := mem_filter.mp fj
        apply inj (show 0 < i from lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp xi).1)
          (show 0 < j from lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp xj).1)
        omega
      _ ≤ (U.image left).card + (U.image right).card := card_union_le _ _
      _ ≤ U.card + U.card := add_le_add card_image_le card_image_le
      _ ≤ _ := by
        have hu : U.card ≤ B.card + E.card := card_union_le _ _
        omega
  rw [card_sdiff_of_subset (show T ⊆ F from filter_subset _ _)] at next
  change F.card ≤ 2 * (B.card + E.card) + m
  omega

-- Descend from height 4N to N/2. The factor 6 leaves enough room
-- to pay for the two endpoints and the finitely many small successors.
lemma descend_height (growth : H1) (transfer : H2) (m p : ℕ) (hm : 0 < m)
    (miss : ¬ ∃ i : ℕ, 0 < i ∧ a i = m) (hp : p.Prime) (dvd : p ∣ m)
    (r : ℕ) (hr : r ≤ 350) :
    ∀ k : ℕ, ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
      k * #{i ∈ Icc 2 N | (400-r)*N < 100*a i} ≤ N := by
  induction r with
  | zero =>
    intro k
    obtain ⟨B, hB⟩ := growth k
    refine ⟨B, fun N hN => le_trans (Nat.mul_le_mul_left k (card_le_card ?_)) (hB N hN)⟩
    intro i hi
    obtain ⟨h, high⟩ := mem_filter.mp hi
    obtain ⟨lo, up⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, up⟩, Or.inr (by omega)⟩
  | succ r ih =>
    let t := 400 - (r+1)
    have lo : 50 ≤ t := by dsimp only [t]; omega
    have hi : t < 400 := by dsimp only [t]; omega
    have hsucc : 400-r = t+1 := by dsimp only [t]; omega
    apply transfer p hp t lo hi
    intro k
    obtain ⟨L, hL⟩ := ih (by omega) (6*k)
    obtain ⟨M, hM⟩ := growth (6*k)
    rw [hsucc] at hL
    refine ⟨L + M + 1000*(m+1) + 3*k*m, ?_⟩
    intro N hN
    have comp := Nat.mul_le_mul_left k (compare_counts m p t N hm miss hp dvd lo (by omega))
    have old := hL N (by omega)
    have exc := hM N (by omega)
    have tiny : 3*k*m ≤ N := by omega
    nlinarith only [comp, old, exc, tiny]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359799.main := by
  intro growth transfer
  refine ⟨fun i hi => (fresh i hi).1, inj, ?_⟩
  intro m hm
  change 0 < m at hm
  change ∃ i : ℕ, 0 < i ∧ a i = m
  by_cases one : m = 1
  · exact ⟨1, Nat.one_pos, show a 1 = m from one.symm⟩
  by_contra miss
  obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd one
  obtain ⟨B, bound⟩ := descend_height growth transfer m p hm miss hp dvd 350 (by decide) 4
  let N := B + 20
  let J := Icc 2 N
  let T := J.filter (fun i => 50*N < 100*a i)
  have high : 4*T.card ≤ N := bound N (by dsimp only [N]; omega)
  have low : (J \ T).card ≤ (range (N/2+1)).card := by
    apply card_le_card_of_injOn a
    · intro i hi
      obtain ⟨hJ, hT⟩ := mem_sdiff.mp hi
      have h : ¬ 50*N < 100*a i := fun e => hT (mem_filter.mpr ⟨hJ, e⟩)
      exact mem_range.mpr (by omega)
    · intro i hi j hj he
      have il : 2 ≤ i := (mem_Icc.mp (mem_sdiff.mp hi).1).1
      have jl : 2 ≤ j := (mem_Icc.mp (mem_sdiff.mp hj).1).1
      exact inj (show 0 < i by omega) (show 0 < j by omega) he
  have sub : T ⊆ J := filter_subset _ _
  rw [card_range, card_sdiff_of_subset sub] at low
  have size : J.card = N+1-2 := by dsimp only [J]; rw [Nat.card_Icc]
  have big : 20 ≤ N := by dsimp only [N]; omega
  omega

end
end OMA.R_oeis_a359799_R2

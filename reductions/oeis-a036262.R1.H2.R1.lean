import OMAReductions.R_oeis_a036262_R1

-- Reduction oeis-a036262.R1.H2.R1 of step oeis-a036262.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a036262_R1_H2_R1

/-!
Gilbreath's conjecture beyond row 500

We prove the requested rows through 1024 by checking just row 35 of the array
on the first 1025 primes. Absolute differences preserve its upper bound of two.
Parity then fixes the left edge.

For a longer prefix of n positive even gaps, take b to be the integer fourth root
of n and sample rows 2 + tb at m = floor((n-2)/(2b)) times. These tests end in the
upper half of the triangle and never inspect column zero. A passing row has no
window of length b+1 whose nonzero values consist of a single value D ≥ 4.
Windows containing only zeros are harmless.

If the maximum M > 0 at the top of a triangle survives to its bottom, its top
contains M and uses only 0 and M. Thus on a passing row the cap on the even
entries drops by two in b steps unless it is already at most two. Any subset of
passing rows works. The first difference of the positive even gaps saves another
two, which accounts for the additive four in the gap estimate.

The use of two-valued blocks is motivated by Chase, Hunter and Tao,
arXiv:2607.08712, Section 1.4. The argument here counts sampled rows directly.
The two estimates below remain open. Numerical tests for 1024 ≤ n ≤ 50000
found at most six failing samples per prefix. For n = 1024 there were 96 passing
rows among 102, and the argument needs only 25.
-/

open OMA.S_oeis_a036262

/-- An explicit bound on the gaps between consecutive odd primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 1024 ≤ n →
    let b := Nat.sqrt (Nat.sqrt n)
    let m := (n-2) / (2*b)
    ∀ j, 1 ≤ j → j ≤ n →
      Nat.dist (Nat.nth Nat.Prime (j+1)) (Nat.nth Nat.Prime j) ≤ 2*(m/4)+4

/-- At least floor(m/4) of the sampled rows have no positive two-valued obstruction. -/
def H2 : Prop :=
  ∀ n : ℕ, 1024 ≤ n →
    let b := Nat.sqrt (Nat.sqrt n)
    let m := (n-2) / (2*b)
    ∃ G : Finset ℕ, G ⊆ Finset.range m ∧ m/4 ≤ G.card ∧
      ∀ t ∈ G, ∀ j, 1 ≤ j → j + (t+1)*b+1 ≤ n → ∀ D : ℕ, 4 ≤ D →
        ¬ ((∀ i ≤ b, T (t*b+2) (j+i) = 0 ∨ T (t*b+2) (j+i) = D) ∧
          (∃ i ≤ b, T (t*b+2) (j+i) = D))

lemma edge_start : T 1 0 = 1 := by
  simp [T, Nat.dist, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]

-- Inspired by nth_prime_odd in proofs/oeis-a236481.R1.H1.lean, line 8,
-- open-math-agents 2b01440ad327bb932201782f111f117a0d1d4803.
lemma odd_tail (j : ℕ) (hj : 1 ≤ j) : Nat.nth Nat.Prime j % 2 = 1 := by
  have hb := Nat.add_two_le_nth_prime j
  rcases (Nat.prime_nth_prime j).eq_two_or_odd with e|o
  · omega
  · exact o

lemma column_even (r j : ℕ) (hj : 1 ≤ j) : T (r+1) j % 2 = 0 := by
  induction r generalizing j with
  | zero =>
    have l := odd_tail j hj
    have u := odd_tail (j+1) (by omega)
    simp only [T, Nat.dist]
    omega
  | succ r ih =>
    have l := ih j hj
    have u := ih (j+1) (by omega)
    rw [T, Nat.dist]
    omega

lemma dist_cap {x y M : ℕ} (hx : x ≤ M) (hy : y ≤ M) : Nat.dist x y ≤ M := by
  unfold Nat.dist
  omega

lemma lift_cap {r j b M : ℕ} (cap : ∀ i ≤ b, T r (j+i) ≤ M) :
    T (r+b) j ≤ M := by
  induction b generalizing r with
  | zero => simpa using cap 0 (by omega)
  | succ b ih =>
    rw [show r + b.succ = r+1+b by omega]
    apply ih
    intro i hi
    rw [T, Nat.add_assoc]
    exact dist_cap (cap _ (by omega)) (cap _ (by omega))

-- An adjacent difference of M pins both endpoints. A difference of zero copies a value.
lemma binary_segment {M b : ℕ} (f : ℕ → ℕ) (cap : ∀ i ≤ b+1, f i ≤ M)
    (edges : ∀ i ≤ b, Nat.dist (f (i+1)) (f i) = 0 ∨ Nat.dist (f (i+1)) (f i) = M)
    (hit : ∃ i ≤ b, Nat.dist (f (i+1)) (f i) = M) :
    ∀ i ≤ b+1, f i = 0 ∨ f i = M := by
  have reach (i : ℕ) (hi : i ≤ b+1) :
      f i = f 0 ∨ ((f 0 = 0 ∨ f 0 = M) ∧ (f i = 0 ∨ f i = M)) := by
    induction i with
    | zero => exact Or.inl rfl
    | succ i ih =>
      have h := ih (by omega)
      have e := edges i (by omega)
      have u := cap i (by omega)
      have v := cap (i+1) hi
      unfold Nat.dist at e
      omega
  obtain ⟨j,hj,e⟩ := hit
  have z := reach j (by omega)
  have l := cap j (by omega)
  have h := cap (j+1) (by omega)
  unfold Nat.dist at e
  have a : f 0 = 0 ∨ f 0 = M := by omega
  intro i hi
  rcases reach i hi with eq|u
  · exact eq.symm ▸ a
  · exact u.2

-- Propagate the extremal value back through the triangle.
lemma cap_hit {r j b M : ℕ} (cap : ∀ i ≤ b, T r (j+i) ≤ M) (pos : 0 < M)
    (high : T (r+b) j = M) :
    (∀ i ≤ b, T r (j+i) = 0 ∨ T r (j+i) = M) ∧ (∃ i ≤ b, T r (j+i) = M) := by
  induction b generalizing r with
  | zero =>
    simp only [Nat.add_zero] at high
    refine ⟨?_, ⟨0, le_rfl, high⟩⟩
    intro i hi
    have e : i = 0 := by omega
    exact Or.inr (by simpa [e] using high)
  | succ b ih =>
    have nextCap (i : ℕ) (hi : i ≤ b) : T (r+1) (j+i) ≤ M := by
      rw [T, Nat.add_assoc]
      exact dist_cap (cap _ (by omega)) (cap _ (by omega))
    rw [show r + b.succ = r+1+b by omega] at high
    obtain ⟨all, hit⟩ := ih nextCap high
    simp only [T, Nat.add_assoc] at all hit
    refine ⟨binary_segment (fun i => T r (j+i)) cap all hit, ?_⟩
    obtain ⟨i,hi,e⟩ := hit
    have l := cap i (by omega)
    have u := cap (i+1) (by omega)
    unfold Nat.dist at e
    by_cases h : T r (j+i) = M
    · exact ⟨i, by omega, h⟩
    · exact ⟨i+1, by omega, by omega⟩

lemma descend {r j b d : ℕ} (hj : 1 ≤ j) (cap : ∀ i ≤ b, T (r+1) (j+i) ≤ 2*d+4)
    (no : ¬ ((∀ i ≤ b, T (r+1) (j+i) = 0 ∨ T (r+1) (j+i) = 2*d+4) ∧
      (∃ i ≤ b, T (r+1) (j+i) = 2*d+4))) :
    T (r+b+1) j ≤ 2*d+2 := by
  have even := column_even (r+b) j hj
  have high := lift_cap cap
  have e : r+1+b = r+b+1 := by omega
  rw [e] at high
  by_contra! h
  exact no (cap_hit cap (by omega) (by rw [e]; omega))

lemma edge_odd (r : ℕ) : T (r+1) 0 % 2 = 1 := by
  induction r with
  | zero => rw [edge_start]
  | succ r ih =>
    have h := column_even r 1 (by decide)
    rw [T]
    rcases le_total (T (r+1) 1) (T (r+1) 0) with le|le
    · rw [Nat.dist_eq_sub_of_le le]
      omega
    · rw [Nat.dist_eq_sub_of_le_right le]
      omega

-- Relate the finite prime filter to the indexing in the original statement.
lemma primes_upto (N : ℕ) :
    let P := (List.range N).filter (fun i => decide (Nat.Prime i))
    P.length = Nat.count Nat.Prime N ∧ ∀ i, ∀ h : i < P.length, P[i] = Nat.nth Nat.Prime i := by
  induction N with
  | zero => simp
  | succ n ih =>
    let L := (List.range n).filter (fun i => decide (Nat.Prime i))
    have e : L.length = Nat.count Nat.Prime n := ih.1
    have pr (i : ℕ) (h : i < L.length) : L[i] = Nat.nth Nat.Prime i := ih.2 i h
    dsimp only
    rw [List.range_succ, List.filter_append, Nat.count_succ]
    by_cases hn : Nat.Prime n
    · rw [show [n].filter (fun i => decide (Nat.Prime i)) = [n] by simp [hn], if_pos hn]
      change (L ++ [n]).length = _ ∧ ∀ i, ∀ h : i < (L ++ [n]).length, (L ++ [n])[i] = Nat.nth Nat.Prime i
      refine ⟨by simp [e], ?_⟩
      intro i hi
      by_cases h : i < L.length
      · rw [List.getElem_append_left h]
        exact pr _ h
      · have idx : i = Nat.count Nat.Prime n := by simp only [List.length_append, List.length_singleton] at hi; omega
        rw [List.getElem_append_right (by omega), List.getElem_singleton, idx, Nat.nth_count hn]
    · rw [show [n].filter (fun i => decide (Nat.Prime i)) = [] by simp [hn],
        List.append_nil, if_neg hn, Nat.add_zero]
      exact ih

lemma finite_rows {P : List ℕ}
    (pr : ∀ i, ∀ h : i < P.length, P[i] = Nat.nth Nat.Prime i) (k : ℕ) :
    let A := Nat.rec (motive := fun _ => List ℕ) P (fun _ L => List.zipWith Nat.dist L.tail L) k
    ∀ i, ∀ h : i < A.length, A[i] = T k i := by
  induction k with
  | zero => exact pr
  | succ k ih =>
    intro A i h
    let L := Nat.rec (motive := fun _ => List ℕ) P (fun _ X => List.zipWith Nat.dist X.tail X) k
    change i < (List.zipWith Nat.dist L.tail L).length at h
    change (List.zipWith Nat.dist L.tail L)[i] = T (k+1) i
    rw [List.getElem_zipWith, List.getElem_tail, T]
    exact congrArg₂ Nat.dist (ih _ _) (ih _ _)

-- For inputs below 8168 it suffices to test divisors from 2 through 90.
lemma filter_eq :
    (List.range 8168).filter (fun i => decide (Nat.Prime i)) =
      (List.range 8168).filter (fun x =>
        decide (2 ≤ x) && (List.range 89).all (fun y =>
          decide (x < (y+2)*(y+2) ∨ x%(y+2) ≠ 0))) := by
  apply List.filter_congr
  intro x hx
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Nat.prime_def_le_sqrt, Nat.dvd_iff_mod_eq_zero]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h y _
    by_cases lt : x < (y+2)*(y+2)
    · exact Or.inl lt
    exact Or.inr (h _ (by omega) (Nat.le_sqrt.mpr (by omega)))
  · intro h m hm hs
    have z : Nat.sqrt x < 91 := Nat.sqrt_lt.mpr (by apply List.mem_range.mp at hx; omega)
    have q := h (m-2) (by omega)
    rw [Nat.sub_add_cancel hm] at q
    exact q.resolve_left (not_lt_of_ge (Nat.le_sqrt.mp hs))

lemma seed_from_list (N u k K : ℕ) (hk : 1 ≤ k) (hu : u ≤ k) (hK : k ≤ K)
    (cert : let P := (List.range N).filter (fun i => decide (Nat.Prime i))
            let A := Nat.rec (motive := fun _ => List ℕ) P (fun _ L => List.zipWith Nat.dist L.tail L) u
            A.length = K-u+1 ∧ A.all (fun x => decide (x ≤ 2)) = true) :
    T k 0 = 1 := by
  let P := (List.range N).filter (fun i => decide (Nat.Prime i))
  let A := Nat.rec (motive := fun _ => List ℕ) P (fun _ L => List.zipWith Nat.dist L.tail L) u
  have bounded (i : ℕ) (h : i ≤ k-u) : T u (0+i) ≤ 2 := by
    have hi : i < A.length := by rw [cert.1]; omega
    have v : A[i] ≤ 2 := of_decide_eq_true (List.all_eq_true.mp cert.2 _ (List.getElem_mem hi))
    rw [Nat.zero_add, ← finite_rows (primes_upto N).2 u i hi]
    exact v
  have t := lift_cap bounded
  rw [Nat.add_sub_of_le hu] at t
  have o := edge_odd (k-1)
  rw [Nat.sub_add_cancel hk] at o
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3500000 in
lemma small_certificate :
    let P := (List.range 8168).filter (fun i => decide (Nat.Prime i))
    let A := Nat.rec (motive := fun _ => List ℕ) P (fun _ L => List.zipWith Nat.dist L.tail L) 35
    A.length = 990 ∧ A.all (fun x => decide (x ≤ 2)) = true := by
  rw [filter_eq]
  decide +kernel

lemma certified_range (k : ℕ) (lo : 35 ≤ k) (hi : k ≤ 1024) : T k 0 = 1 :=
  seed_from_list 8168 35 k 1024 (by omega) lo hi small_certificate

lemma gap_pos (j : ℕ) (hj : 1 ≤ j) : 2 ≤ T 1 j := by
  have h := column_even 0 j hj
  have u := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self j)
  change Nat.nth Nat.Prime j < Nat.nth Nat.Prime (j+1) at u
  change T 1 j % 2 = 0 at h
  simp only [T, Nat.dist] at h ⊢
  omega

lemma initial_drop {n m : ℕ}
    (gaps : ∀ j, 1 ≤ j → j ≤ n → T 1 j ≤ 2*m+4) (j : ℕ) (hj : 1 ≤ j) (fit : j+1 ≤ n) :
    T 2 j ≤ 2*m+2 := by
  have a := gaps j hj (by omega)
  have b := gaps (j+1) (by omega) fit
  have x := gap_pos j hj
  have y := gap_pos (j+1) (by omega)
  rw [T, Nat.dist]
  omega

-- After t blocks the cap depends on the number of selected rows still unused.
lemma scheduled {n b m : ℕ} (room : m*b+2 ≤ n)
    (G : Finset ℕ) (part : G ⊆ Finset.range m)
    (gaps : ∀ j, 1 ≤ j → j ≤ n → T 1 j ≤ 2*G.card+4)
    (blocks : ∀ t ∈ G, ∀ j, 1 ≤ j → j + (t+1)*b+1 ≤ n → ∀ D : ℕ, 4 ≤ D →
      ¬ ((∀ i ≤ b, T (t*b+2) (j+i) = 0 ∨ T (t*b+2) (j+i) = D) ∧
        (∃ i ≤ b, T (t*b+2) (j+i) = D))) :
    T n 1 ≤ 2 := by
  let used := fun t : ℕ => ((Finset.range t).filter fun u => u ∈ G).card
  have left (t : ℕ) : used t ≤ G.card :=
    Finset.card_le_card (fun _ h => (Finset.mem_filter.mp h).2)
  have bound (t : ℕ) (ht : t ≤ m) (j : ℕ) (hj : 1 ≤ j) (fit : j+t*b+1 ≤ n) :
      T (t*b+2) j ≤ 2*(G.card-used t)+2 := by
    induction t generalizing j with
    | zero => simpa [used] using initial_drop gaps j hj (by simpa using fit)
    | succ t ih =>
      have prev (i : ℕ) (hi : i ≤ b) : T (t*b+2) (j+i) ≤ 2*(G.card-used t)+2 :=
        ih (by omega) (j+i) (by omega) (by rw [Nat.succ_mul] at fit; omega)
      by_cases good : t ∈ G
      · have step : used (t+1) = used t + 1 := by
          simp [used, Finset.range_add_one, Finset.filter_insert, good]
        let d := G.card - used (t+1)
        have cap (i : ℕ) (hi : i ≤ b) : T (t*b+2) (j+i) ≤ 2*d+4 := by
          have v := prev i hi
          have l := left (t+1)
          unfold d
          omega
        have block := blocks t good j hj fit (2*d+4) (by omega)
        rw [show t.succ*b+2 = t*b+1+b+1 by rw [Nat.succ_mul]; omega]
        exact descend (r := t*b+1) (d:=d) hj cap block
      · have step : used (t+1) = used t := by
          simp [used, Finset.range_add_one, Finset.filter_insert, good]
        rw [step, show t.succ*b+2 = t*b+2+b by rw [Nat.succ_mul]; omega]
        exact lift_cap prev
  have all : used m = G.card := by
    apply congrArg Finset.card
    ext i
    exact Finset.mem_filter.trans (and_iff_right_of_imp (fun hi => part hi))
  let s := n-(m*b+2)
  have last (i : ℕ) (hi : i ≤ s) : T (m*b+2) (1+i) ≤ 2 := by
    simpa [all] using bound m le_rfl (1+i) (by omega) (by unfold s at hi; omega)
  have e := lift_cap last
  rwa [show m*b+2+s = n by unfold s; omega] at e

lemma second_column_cap (gap : H1) (enough : H2) (n : ℕ) (hn : 1024 ≤ n) : T n 1 ≤ 2 := by
  let b := Nat.sqrt (Nat.sqrt n)
  let m := (n-2) / (2*b)
  have room : m*b+2 ≤ n := by
    have h : m*(2*b) ≤ n-2 := Nat.div_mul_le_self _ _
    rw [mul_left_comm] at h
    omega
  obtain ⟨G,part,card,blocks⟩ := enough n hn
  change m/4 ≤ G.card at card
  refine scheduled room G part ?_ blocks
  intro j hj fit
  have h : T 1 j ≤ 2*(m/4)+4 := gap n hn j hj fit
  omega

theorem main : H1 → H2 → OMA.R_oeis_a036262_R1.H2 := by
  intro gap enough k hk
  have claim (n : ℕ) (hn : 1024 ≤ n) : T n 0 = 1 := by
    induction n, hn using Nat.le_induction with
    | base => exact certified_range 1024 (by decide) le_rfl
    | succ n hn ih =>
      have c := second_column_cap gap enough n hn
      have e := column_even (n-1) 1 (by decide)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at e
      have vals : T n 1 = 0 ∨ T n 1 = 2 := by omega
      change Nat.dist (T n 1) (T n 0) = 1
      rw [ih]
      rcases vals with v | v <;> rw [v] <;> decide
  by_cases h : k ≤ 1024
  · exact certified_range k (by omega) h
  exact claim k (by omega)

end OMA.R_oeis_a036262_R1_H2_R1

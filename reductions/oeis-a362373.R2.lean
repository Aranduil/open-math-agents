import OMAStatements.S_oeis_a362373

-- Reduction oeis-a362373.R2 of OEIS A362373
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A362373
-- The idea of a late subtraction and its two-step propagation also occurs
-- in @vavo's public notes on this problem. The bounds, counting proof and
-- boundary formulation below are independent.

namespace OMA.R_oeis_a362373_R2
open OMA.S_oeis_a362373 Finset

/-- At time n either n has already appeared, or the adjacent terms
at times n-1 and n have absolute difference n. -/
lemma edge {f : ℕ → ℕ} (hf : IsA362373 f) {n : ℕ} (hn : 1 ≤ n)
    (new : ¬ ∃ i < n, f i = n) :
    f n = f (n-1)+n ∨ f (n-1) = f n+n := by
  have h := ((hf.2 n hn).2 new)
  split at h
  · right; omega
  · exact Or.inl h

lemma covered {f : ℕ → ℕ} (hf : IsA362373 f) {N : ℕ} {S : Finset ℕ}
    (all : ∀ i ≤ N, f i ∈ S) {n : ℕ} (hn : n ≤ N) :
    ∃ a ∈ S, ∃ b ∈ S, a = b+n := by
  by_cases old : ∃ i < n, f i = n
  · obtain ⟨i,hi,hit⟩ := old
    exact ⟨f i, all _ (by omega),f 0,all _ (by omega),by rw [hf.1,hit,zero_add]⟩
  by_cases z : n = 0
  · exact ⟨f 0, all _ (by omega),f 0,all _ (by omega),by rw [z,add_zero]⟩
  rcases edge hf (by omega : 1 ≤ n) old with h|h
  · exact ⟨f n,all _ hn,f (n-1),all _ (by omega),h⟩
  · exact ⟨f (n-1),all _ (by omega),f n,all _ hn,h⟩

/-- In fact the visited values through N give a complete difference
basis for the interval [0,N], with the following cardinality bound. -/
lemma count {f : ℕ → ℕ} (hf : IsA362373 f) {N : ℕ} {S : Finset ℕ}
    (all : ∀ i ≤ N, f i ∈ S) : 2*N + S.card ≤ S.card^2 := by
  let U := S.offDiag
  have a : Icc 1 N ⊆ (U.filter (fun p => p.2 < p.1)).image (fun p => p.1-p.2) := by
    intro n hn
    obtain ⟨h,k⟩ := mem_Icc.mp hn
    obtain ⟨x,hx,y,hy,e⟩ := covered hf all k
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨hx,hy,by dsimp; omega⟩,by dsimp; omega⟩,by dsimp; omega⟩
  have b : Icc 1 N ⊆ (U.filter (fun p => ¬ p.2 < p.1)).image (fun p => p.2-p.1) := by
    intro n hn
    obtain ⟨h,k⟩ := mem_Icc.mp hn
    obtain ⟨x,hx,y,hy,e⟩ := covered hf all k
    exact mem_image.mpr ⟨(y,x),mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨hy,hx,by dsimp; omega⟩,by dsimp; omega⟩,by dsimp; omega⟩
  have h := Nat.add_le_add ((card_le_card a).trans card_image_le) ((card_le_card b).trans card_image_le)
  rw [card_filter_add_card_filter_not, Nat.card_Icc] at h
  have h0 : 0 < S.card := card_pos.mpr ⟨f 0,all 0 (by omega)⟩
  change _ ≤ S.offDiag.card at h
  rw [offDiag_card] at h
  have : S.card ≤ S.card*S.card := by nlinarith
  rw [pow_two]; omega

/-- A source i of a response at n is either itself an earlier value,
or the distance from n to an earlier value. The weights charged to a
value v are thus v and |n-v|, each counted only if below n. Together
these contribute at most n, and the value zero contributes nothing. -/
lemma response_bound {f : ℕ → ℕ} (hf : IsA362373 f) {n : ℕ} {S : Finset ℕ}
    (all : ∀ i < n, f i ∈ S) (hn : 0 < n) :
    (∑ i ∈ (range n).filter (fun i => f i = n), i) + n ≤ n*S.card := by
  have sub : (range n).filter (fun i => f i = n) ⊆ S ∪ S.image (Nat.dist n) := by
    intro i hi
    obtain ⟨lt,hit⟩ := mem_filter.mp hi
    have ilt := mem_range.mp lt
    have ip : 1 ≤ i := by
      by_contra! h
      rw [show i = 0 by omega,hf.1] at hit
      omega
    by_cases old : ∃ j < i, f j = i
    · obtain ⟨j,hj,e⟩ := old
      exact mem_union.mpr (Or.inl (e ▸ all j (by omega) : i ∈ S))
    refine mem_union.mpr (Or.inr (mem_image.mpr ⟨f (i-1),all _ (by omega),?_⟩))
    rcases edge hf ip old with h | h
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega)]
      omega
    · rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
  let w := fun i : ℕ => if i < n then i else 0
  have both (v : ℕ) : w v + w (n.dist v) ≤ n := by
    unfold w
    rcases le_total n v with h|h
    · rw [Nat.dist_eq_sub_of_le h]; split_ifs <;> omega
    · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h]; split_ifs <;> omega
  have z : 0 ∈ S := hf.1 ▸ all 0 hn
  have wz : w 0 + w (n.dist 0) = 0 := by
    rw [Nat.dist_comm,Nat.dist_eq_sub_of_le (by omega)]
    simp [w]
  have lim := sum_le_card_nsmul (S.erase 0) (fun v => w v + w (n.dist v)) n
    (fun v _ => both v)
  have erase := sum_erase_add (s := S) (fun v => w v + w (n.dist v)) z
  rw [wz,add_zero] at erase
  rw [erase,card_erase_of_mem z,smul_eq_mul] at lim
  have cap : (∑ v ∈ S, (w v + w (n.dist v))) + n ≤ n*S.card := by
    have pos := card_pos.mpr (show S.Nonempty from ⟨0,z⟩)
    have h := Nat.add_le_add_right lim n
    exact h.trans (by rw [Nat.sub_mul]; have : n ≤ S.card*n := by nlinarith
                      rw [one_mul, Nat.sub_add_cancel this,mul_comm])
  rw [sum_add_distrib] at cap
  refine le_trans (Nat.add_le_add_right ?_ n) cap
  calc
    (∑ i ∈ (range n).filter (fun i => f i = n), i) =
        ∑ i ∈ (range n).filter (fun i => f i = n), w i :=
      sum_congr rfl (fun i hi => (if_pos (mem_range.mp (mem_filter.mp hi).1)).symm)
    _ ≤ ∑ i ∈ S ∪ S.image (Nat.dist n), w i := sum_le_sum_of_subset sub
    _ ≤ (∑ i ∈ S, w i) + ∑ i ∈ S.image (Nat.dist n), w i := by
      rw [← sum_union_inter]
      exact Nat.le_add_right _ _
    _ ≤ (∑ i ∈ S, w i) + ∑ i ∈ S, w (n.dist i) :=
      Nat.add_le_add_left (sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)) _

lemma sharp_term_bound {f : ℕ → ℕ} (hf : IsA362373 f) (n : ℕ) :
    f n + n ≤ n*((range (n+1)).image f).card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n = 0
    · rw [z,hf.1]; omega
    let S := (range n).image f
    let T := (range (n+1)).image f
    have sub : S ⊆ T := image_subset_image (range_mono (by omega))
    have all (i : ℕ) (hi : i < n) : f i ∈ S := mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
    have pos : 0 < S.card := card_pos.mpr ⟨f 0,all _ (by omega)⟩
    have prev (i : ℕ) (hi : i < n) : f i + n ≤ n*S.card := by
      have c : ((range (i+1)).image f).card ≤ S.card :=
        card_le_card (image_subset_image (range_mono hi))
      have w := (ih i hi).trans (Nat.mul_le_mul_left i c)
      nlinarith
    change f n + n ≤ n*T.card
    by_cases old : ∃ j < n, f j = n
    · rw [(hf.2 n (by omega)).1 old]
      exact (response_bound hf all (by omega)).trans (Nat.mul_le_mul_left n (card_le_card sub))
    by_cases repeatHit : f n ∈ S
    · obtain ⟨i,hi,e⟩ := mem_image.mp repeatHit
      rw [← e]
      exact (prev i (mem_range.mp hi)).trans (Nat.mul_le_mul_left _ (card_le_card sub))
    have lt : S.card < T.card := card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨f n,mem_image.mpr ⟨n,mem_range.mpr (by omega),rfl⟩,repeatHit⟩)
    have p := prev (n-1) (by omega)
    have diff := Nat.mul_le_mul_left (n) (show S.card+1 ≤ T.card from lt)
    rcases edge hf (by omega : 1 ≤ n) old with h|h <;> nlinarith

/-- At least m different values occur in [0,m(m−1)²/2], already by an
index no larger than m(m−1)/2. -/
lemma cubic {f : ℕ → ℕ} (hf : IsA362373 f) {m : ℕ} (hm : 1 ≤ m) :
    ∃ n : ℕ, 2*n+m ≤ m^2 ∧ ((range (n+1)).image f).card = m ∧
      ∀ j ≤ n, 2*f j + 2*m^2 ≤ m^3 + m := by
  have aux (i : ℕ) := count (N := i) (S := (range (i+1)).image f) hf
    (fun j hj => mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩)
  have occ : ∃ i, m ≤ ((range (i+1)).image f).card := by
    refine ⟨m^2,?_⟩
    by_contra! h
    have := Nat.pow_le_pow_left h.le 2
    have := aux (m^2)
    nlinarith
  let n := Nat.find occ
  have he : ((range (n+1)).image f).card = m := by
    refine le_antisymm ?_ (Nat.find_spec occ)
    by_cases z : n = 0
    · rw [z]; simpa using hm
    have a := Nat.find_min occ (show n-1 < n by omega)
    rw [show n-1+1=n by omega] at a
    rw [range_add_one,image_insert]
    exact (card_insert_le _ _).trans (by omega)
  have h := aux n
  rw [he] at h
  refine ⟨n,h,he,?_⟩
  intro j hj
  have c : ((range (j+1)).image f).card ≤ m := by
    rw [← he]
    exact card_le_card (image_subset_image (range_mono (by omega)))
  have w := (sharp_term_bound hf j).trans (Nat.mul_le_mul_left j c)
  nlinarith only [w,h,Nat.mul_le_mul_right m h, show j*m+n ≤ n*m+j by nlinarith]

lemma triangle {f : ℕ → ℕ} (hf : IsA362373 f) (n : ℕ) : 2*f n ≤ n*(n+1) := by
  induction n with
  | zero => rw [hf.1]
  | succ n ih =>
    by_cases old : ∃ j < n+1, f j = n+1
    · rw [(hf.2 (n+1) (by omega)).1 old]
      have sub : ((range (n+1)).filter (fun i => f i = n+1)) ⊆ range (n+1) :=
        filter_subset _ _
      have b := sum_le_sum_of_subset (f := fun i => i) sub
      have a := sum_range_id_mul_two (n+1)
      rw [Nat.add_sub_cancel] at a
      nlinarith
    have a := edge hf (by omega : 1 ≤ n+1) old
    rw [Nat.add_sub_cancel] at a
    rcases a with h|h <;> nlinarith

/-- A late occurrence is a first occurrence, and it subtracts. -/
lemma late_sub {f : ℕ → ℕ} (hf : IsA362373 f) {k n : ℕ}
    (late : k*(k+1)+2 < 2*n) (hit : f n = k) :
    (¬ ∃ j < n, f j = n) ∧ f (n-1) = n+k ∧ (∀ j < n, f j ≠ k) := by
  have nk : k < n := by
    by_cases z : k = 0
    · omega
    have : 1 ≤ k := by omega
    nlinarith
  have pos : 1 ≤ n := by omega
  have fresh : ¬ ∃ j < n, f j = n := by
    rintro ⟨j,jlt,hj⟩
    have atj : j ∈ (range n).filter (fun i => f i = n) := mem_filter.mpr ⟨mem_range.mpr jlt,hj⟩
    have le : j ≤ ∑ i ∈ (range n).filter (fun i => f i = n), i :=
      single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) atj
    rw [← (hf.2 n pos).1 ⟨j,jlt,hj⟩, hit] at le
    have a := triangle hf j
    rw [hj] at a
    nlinarith
  have e := (hf.2 n pos).2 fresh
  split at e
  · rename_i cond
    refine ⟨fresh,by omega,?_⟩
    intro j hj
    have := cond.2 j hj
    omega
  · omega

lemma forces {f : ℕ → ℕ} (hf : IsA362373 f) {k n : ℕ}
    (hn : 1 ≤ n) (fresh : ¬ ∃ i < n, f i = n) (prev : f (n-1) = n+k) :
    ∃ j, f j = k := by
  by_cases h : ∃ j < n, f j = k
  · obtain ⟨j,_,hit⟩ := h
    exact ⟨j,hit⟩
  have c : n ≤ f (n-1) ∧ ∀ j < n, f j ≠ f (n-1)-n := by
    rw [prev,Nat.add_sub_cancel_left]
    exact ⟨by omega, fun j hj e => h ⟨j,hj,e⟩⟩
  exact ⟨n,by rw [(hf.2 n hn).2 fresh,if_pos c,prev,Nat.add_sub_cancel_left]⟩

/- This is the remaining test at a right boundary. If the value just
above k has already appeared, then there are only two possible mechanisms
for a late first hit of k, apart from propagation from that upper value.
A multiple response must sum to n+k. Two consecutive subtractions instead
require the higher offset 2*n+k-1, and an unused intermediate value. -/
lemma event {f : ℕ → ℕ} (hf : IsA362373 f) {k n : ℕ}
    (hn : 2 ≤ n) (fresh : ¬ ∃ i < n, f i = n)
    (h : (2 ≤ ((range (n-1)).filter (fun j => f j = n-1)).card ∧
           (∑ j ∈ (range (n-1)).filter (fun j => f j = n-1), j) = n+k) ∨
         ((¬ ∃ j < n-1, f j = n-1) ∧ f (n-2) = 2*n+k-1 ∧
           ∀ j < n-1, f j ≠ n+k)) :
    ∃ j, f j = k := by
  apply forces hf (by omega : 1 ≤ n) fresh
  rcases h with ⟨multi,e⟩|⟨first,e,unseen⟩
  · have pos : 0 < ((range (n-1)).filter (fun j => f j = n-1)).card := by omega
    obtain ⟨j,hj⟩ := card_pos.mp pos
    obtain ⟨a,b⟩ := mem_filter.mp hj
    exact ((hf.2 _ (by omega : 1 ≤ n-1)).1 ⟨j,mem_range.mp a,b⟩).trans e
  · have step := (hf.2 _ (by omega : 1 ≤ n-1)).2 first
    rw [show n-1-1=n-2 by omega] at step
    have v : f (n-2)-(n-1) = n+k := by omega
    rw [v, if_pos ⟨by omega, unseen⟩] at step
    exact step

/-- Conversely, if the value k was hit late and its predecessor step
was an addition, the first occurrence of k+1 was exactly two turns before.
This makes the two boundary tests below necessary as well as sufficient. -/
lemma decompose {f : ℕ → ℕ} (hf : IsA362373 f) {k n : ℕ}
    (late : (k+1)*(k+2)+6 < 2*n) (hit : f n = k) :
    (¬ ∃ i < n, f i = n) ∧
    ((2 ≤ ((range (n-1)).filter (fun j => f j = n-1)).card ∧
         (∑ j ∈ (range (n-1)).filter (fun j => f j = n-1), j) = n+k) ∨
     ((¬ ∃ j < n-1, f j = n-1) ∧ f (n-2) = 2*n+k-1 ∧ ∀ j < n-1, f j ≠ n+k) ∨
     ((¬ ∃ j < n-1, f j = n-1) ∧ f (n-2) = k+1 ∧ ∀ j < n-2, f j ≠ k+1)) := by
  have h : 2 ≤ n := by omega
  obtain ⟨fresh,prev,_⟩ := late_sub hf (by nlinarith) hit
  refine ⟨fresh,?_⟩
  by_cases old : ∃ i < n-1, f i = n-1
  · have s := ((hf.2 (n-1) (by omega)).1 old).symm.trans prev
    refine Or.inl ⟨?_,s⟩
    by_contra! small
    have b := sum_le_card_nsmul ((range (n-1)).filter (fun j => f j = n-1))
      (fun j => j) (n-1) (fun j hj => (mem_range.mp (mem_filter.mp hj).1).le)
    simp only [smul_eq_mul] at b
    have := Nat.mul_le_mul_right (n-1) (show ((range (n-1)).filter
      (fun j => f j = n-1)).card ≤ 1 by omega)
    rw [one_mul] at this
    omega
  have step := (hf.2 (n-1) (by omega)).2 old
  rw [show n-1-1=n-2 by omega] at step
  split at step
  · rename_i z
    refine Or.inr (Or.inl ⟨old,by omega,?_⟩)
    intro j hj
    have := z.2 _ hj
    omega
  · have upper : f (n-2) = k+1 := by omega
    have v := late_sub hf (by rw [show k+1+1=k+2 by omega]; omega : (k+1)*(k+1+1)+2 < 2*(n-2)) upper
    exact Or.inr (Or.inr ⟨old,upper,v.2.2⟩)

lemma propagate {f : ℕ → ℕ} (hf : IsA362373 f) {k m : ℕ} (hi : k < m)
    (upper : f m = k+1) (first : ¬ ∃ j < m+1, f j = m+1)
    (second : ¬ ∃ j < m+2, f j = m+2) : ∃ j, f j = k := by
  apply forces hf (by omega : 1 ≤ m+2) second
  have h := (hf.2 _ (by omega : 1 ≤ m+1)).2 first
  rw [Nat.add_sub_cancel,upper] at h
  have h0 := hf.1
  split at h
  · rename_i z
    have := z.2 0 (by omega)
    omega
  · rw [show m+2-1=m+1 by omega]
    omega

/- Check the first 47 terms and transfer them by uniqueness. -/
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8000 in
lemma initial {f : ℕ → ℕ} (hf : IsA362373 f) {k : ℕ} (hk : k ≤ 20) :
    ∃ n, f n = k := by
  let a : ℕ → ℕ := fun j =>
    [0,1,3,2,6,11,4,11,19,10,9,12,11,24,38,23,7,24,42,8,28,49,27,15,30,5,31,
      22,20,49,24,26,58,25,59,94,130,93,14,53,13,54,18,61,17,62,16].getD j 0
  have table : ∀ i : Fin 47, 1 ≤ i.val →
      a i.val = if (∃ j : Fin i.val, a j.val = i.val) then
        ∑ j ∈ (range i.val).filter (fun j => a j = i.val), j
      else if i.val ≤ a (i.val-1) ∧ ∀ j : Fin i.val, a j.val ≠ a (i.val-1)-i.val
      then a (i.val-1)-i.val else a (i.val-1)+i.val := by
    unfold a
    decide +kernel
  have eq (i : ℕ) (hi : i < 47) : f i = a i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases z : i = 0
      · rw [z,hf.1]; rfl
      have pos : 1 ≤ i := by omega
      have prev (j : ℕ) (hj : j < i) : f j = a j := ih _ hj (by omega)
      have r := table ⟨i,hi⟩ pos
      dsimp only at r
      by_cases old : ∃ j < i, f j = i
      · obtain ⟨j,lt,e⟩ := old
        have mem : ∃ j : Fin i, a j.val = i := ⟨⟨j,lt⟩,(prev j lt).symm.trans e⟩
        rw [r,if_pos mem,(hf.2 i pos).1 ⟨j,lt,e⟩]
        have filt : (range i).filter (fun j => f j = i) =
            (range i).filter (fun j => a j = i) := by
          exact filter_congr (fun j hj => by rw [prev j (mem_range.mp hj)])
        rw [filt]
      · have miss : ¬ ∃ j : Fin i, a j.val = i := by
          rintro ⟨j,hj⟩
          exact old ⟨j.val,j.isLt,(prev _ j.isLt).trans hj⟩
        rw [r,if_neg miss,(hf.2 i pos).2 old,prev (i-1) (by omega)]
        have e : (∀ j < i, f j ≠ a (i-1)-i) ↔ (∀ j : Fin i, a j.val ≠ a (i-1)-i) := by
          constructor
          · intro h j
            rw [← prev _ j.isLt]
            exact h _ j.isLt
          · intro h j hj
            rw [prev _ hj]; exact h ⟨j,hj⟩
        simp only [e]
  have covers : ∀ k : Fin 21, ∃ j : Fin 47, a j.val = k.val := by
    unfold a
    decide +kernel
  obtain ⟨j,hj⟩ := covers ⟨k,by omega⟩
  exact ⟨j.val,(eq _ j.isLt).trans hj⟩

/- At a hole k, the occurrence of k+1 is either in the explicit early
window, or it is a unique subtraction. In the latter case one of the
next two input positions must be occupied, or the hole fills immediately.
Both tests ask for one of the same two arithmetic events. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℕ), IsA362373 f → ∀ k m : ℕ, 21 ≤ k →
    (∀ j, 2*j ≤ (k+1)*(k+2)+6 → f j ≠ k) →
    2*m ≤ (k+1)*(k+2)+2 → f m = k+1 →
    ∃ n : ℕ, (k+1)*(k+2)+6 < 2*n ∧ (¬ ∃ i < n, f i = n) ∧
      ((2 ≤ ((range (n-1)).filter (fun j => f j = n-1)).card ∧
        (∑ j ∈ (range (n-1)).filter (fun j => f j = n-1), j) = n+k) ∨
       ((¬ ∃ j < n-1, f j = n-1) ∧ f (n-2) = 2*n+k-1 ∧ ∀ j < n-1, f j ≠ n+k))

def H2 : Prop :=
  ∀ (f : ℕ → ℕ), IsA362373 f → ∀ k m : ℕ, 21 ≤ k →
    (∀ j, 2*j ≤ (k+1)*(k+2)+6 → f j ≠ k) →
    (k+1)*(k+2)+2 < 2*m → f m = k+1 → (∀ j < m, f j ≠ k+1) →
    (¬ ∃ j < m, f j = m) → f (m-1) = m+(k+1) →
    ((∃ i < m+1, f i = m+1) ∨ (∃ i < m+2, f i = m+2)) →
    ∃ n : ℕ, (k+1)*(k+2)+6 < 2*n ∧ (¬ ∃ i < n, f i = n) ∧
      ((2 ≤ ((range (n-1)).filter (fun j => f j = n-1)).card ∧
        (∑ j ∈ (range (n-1)).filter (fun j => f j = n-1), j) = n+k) ∨
       ((¬ ∃ j < n-1, f j = n-1) ∧ f (n-2) = 2*n+k-1 ∧ ∀ j < n-1, f j ≠ n+k))

/-- Necessity of both tests. In particular they introduce no extra
number-theoretic conjecture beyond the original assertion. -/
lemma necessary (surj : ∀ f, IsA362373 f → ∀ k, ∃ j, f j = k) : H1 ∧ H2 := by
  constructor
  · intro f hf k m _ absent early up
    obtain ⟨n,hit⟩ := surj f hf k
    have late : (k+1)*(k+2)+6 < 2*n := by
      by_contra! h; exact absent n h hit
    obtain ⟨fresh,e⟩ := decompose hf late hit
    refine ⟨n,late,fresh,?_⟩
    rcases e with a|b|⟨_,_,first⟩
    · exact Or.inl a
    · exact Or.inr b
    · exact (first m (by omega) up).elim
  · intro f hf k m _ absent _ up first _ _ block
    obtain ⟨n,hit⟩ := surj f hf k
    have late : (k+1)*(k+2)+6 < 2*n := by
      by_contra! h; exact absent n h hit
    obtain ⟨fresh,e⟩ := decompose hf late hit
    refine ⟨n,late,fresh,?_⟩
    rcases e with a|b|⟨prev,upper,earliest⟩
    · exact Or.inl a
    · exact Or.inr b
    · have e : m+2 = n := by
        have : ¬m < n-2 := fun h => earliest m h up
        have : ¬ n-2 < m := fun h => first _ h upper
        omega
      have e' : m+1 = n-1 := by omega
      rw [e,e'] at block
      exact (block.elim prev fresh).elim

lemma downward (a : H1) (b : H2) {f : ℕ → ℕ} (hf : IsA362373 f) {k : ℕ}
    (up : ∃ j, f j = k+1) : ∃ j, f j = k := by
  by_cases small : k ≤ 20
  · exact initial hf small
  obtain ⟨m,hm⟩ := up
  by_contra missing
  have absent (j : ℕ) (_ : 2*j ≤ (k+1)*(k+2)+6) : f j ≠ k := fun e => missing ⟨j,e⟩
  by_cases early : 2*m ≤ (k+1)*(k+2)+2
  · obtain ⟨n,late,fresh,e⟩ := a f hf k m (by omega) absent early hm
    exact missing (event hf (by omega : 2 ≤ n) fresh e)
  obtain ⟨unseen,prev,first⟩ := late_sub hf
    (by rw [show k+1+1=k+2 by omega]; omega : (k+1)*(k+1+1)+2 < 2*m) hm
  have block : (∃ i < m+1, f i = m+1) ∨ (∃ i < m+2, f i = m+2) := by
    by_contra h
    exact missing (propagate hf (by nlinarith : k < m) hm
      (fun v => h (Or.inl v)) (fun v => h (Or.inr v)))
  obtain ⟨n,late,fresh,e⟩ := b f hf k m (by omega) absent (by omega) hm first unseen prev block
  exact missing (event hf (by omega : 2 ≤ n) fresh e)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362373.main := by
  intro a b f hf k
  obtain ⟨n,_,size,_⟩ := cubic hf (by omega : 1 ≤ k+2)
  have above : ∃ j ≤ n, k < f j := by
    by_contra! small
    have sub : (range (n+1)).image f ⊆ range (k+1) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have le := small j (by have := mem_range.mp hj; omega)
      exact mem_range.mpr (by omega)
    have := card_le_card sub
    rw [size,card_range] at this
    omega
  obtain ⟨j,_,lt⟩ := above
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le lt.le
  have back (d : ℕ) (h : ∃ i, f i = k+d) : ∃ i, f i = k := by
    induction d with
    | zero => exact h
    | succ d ih => exact ih (downward a b hf h)
  exact back l ⟨j,hl⟩

end OMA.R_oeis_a362373_R2

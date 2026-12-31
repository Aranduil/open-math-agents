import OMAStatements.S_oeis_a226076

namespace OMA.S_oeis_a226076

open PowerSeries





/-! ## The set S and its increasing enumeration g -/

/-- Membership in S = {4^k, 9*4^k, 289*4^k}. -/
def InS (x : ℕ) : Prop := ∃ k, x = 4 ^ k ∨ x = 9 * 4 ^ k ∨ x = 289 * 4 ^ k

lemma mult (x : ℕ) (h : InS x) : InS (4*x) := by
  obtain ⟨k,p⟩ := h
  exact ⟨k+1,by rw [pow_succ];omega⟩

-- The first nine values determine the increasing enumeration by rescaling.
def g : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 9
  | 3 => 16
  | 4 => 36
  | 5 => 64
  | 6 => 144
  | 7 => 256
  | 8 => 289
  | n+9 => 4 * g (n+6)

lemma g_shift (k : ℕ) (hk : 6 ≤ k) : g (k+3) = 4 * g k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [g]

lemma g_mono : StrictMono g := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n<9
    · interval_cases n <;> decide
    · obtain ⟨i,rfl⟩ : ∃ i,n=i+9 := ⟨n-9,by omega⟩
      rw [g_shift (i+6) (by omega),g_shift (i+7) (by omega)]
      have h := ih (i+6) (by omega)
      simp [Nat.add_assoc] at h
      omega

lemma g_inS (n : ℕ) : InS (g n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n<9
    · have v : ∀ i<9, ∃ k<5, g i=4^k ∨ g i=9*4^k ∨ g i=289*4^k := by decide +kernel
      obtain ⟨k,_,p⟩ := v n hn
      exact ⟨k,p⟩
    · obtain ⟨i,rfl⟩ : ∃ i,n=i+9 := ⟨n-9,by omega⟩
      rw [g]
      exact mult _ (ih (i+6) (by omega))

lemma g_surj (x : ℕ) (h : InS x) : ∃ i, g i=x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    obtain ⟨k,p⟩ := h
    by_cases z : x<576
    · have v : ∀ y<576, (∃ i<5, y=4^i ∨ y=9*4^i ∨ y=289*4^i) →
          ∃ i<9, g i=y := by decide +kernel
      have u : k<5 := by
        by_contra! w
        have := Nat.pow_le_pow_right (by decide : 0 < 4) w
        omega
      obtain ⟨i,_,e⟩ := v x z ⟨k,u,p⟩
      exact ⟨i,e⟩
    · cases k with
      | zero => norm_num at p; omega
      | succ k =>
        rw [pow_succ] at p
        obtain ⟨i,u⟩ := ih (x/4) (by omega) ⟨k,by omega⟩
        have h6 : 6 ≤ i := g_mono.le_iff_le.mp (by rw [u]; change 144 ≤ x/4; omega)
        exact ⟨i+3,by rw [g_shift i h6,u]; omega⟩

lemma g_pos (k : ℕ) : 0 < g k := by
  have : g 0 ≤ g k := g_mono.monotone (Nat.zero_le k)
  have h0 : g 0 = 1 := rfl
  omega

lemma g_isSquare (k : ℕ) : IsSquare (g k) := by
  obtain ⟨j, hj | hj | hj⟩ := g_inS k
  · exact ⟨2 ^ j, by rw [hj, ← mul_pow]; norm_num⟩
  · exact ⟨3 * 2 ^ j, by rw [hj]; ring_nf; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring⟩
  · exact ⟨17 * 2 ^ j, by rw [hj]; ring_nf; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring⟩

/-! ## Sums of distinct elements of S -/

/-- The subset sums of {1, 9, 289}. -/
def Dset : Finset ℕ := {0, 1, 9, 10, 289, 290, 298, 299}

lemma inS_pos (t : ℕ) (ht : InS t) : 0 < t := by
  obtain ⟨k, hk | hk | hk⟩ := ht <;> rw [hk] <;> positivity

lemma inS_odd (t : ℕ) (ht : InS t) (h4 : ¬ 4 ∣ t) : t = 1 ∨ t = 9 ∨ t = 289 := by
  obtain ⟨_|k,p⟩ := ht
  · simpa using p
  · rw [pow_succ] at p; omega

lemma inS_div4 (t : ℕ) (ht : InS t) (h4 : 4 ∣ t) : InS (t / 4) := by
  obtain ⟨_|k,p⟩ := ht
  · norm_num at p; omega
  · rw [pow_succ] at p; exact ⟨k,by omega⟩

lemma dset_sums : ∀ U ∈ ({1, 9, 289} : Finset ℕ).powerset, U.sum id ∈ Dset := by decide

/-- A finite sum of distinct elements of S is d + 4 * (a finite sum of distinct elements of S),
with d a subset sum of {1, 9, 289}; the new elements are a quarter of old ones. -/
lemma split_sum (T : Finset ℕ) (hT : ∀ t ∈ T, InS t) :
    ∃ d ∈ Dset, ∃ T' : Finset ℕ, (∀ t' ∈ T', InS t' ∧ 4 * t' ∈ T) ∧
      T.sum id = d + 4 * T'.sum id := by
  refine ⟨(T.filter (fun t => ¬ 4 ∣ t)).sum id, ?_, (T.filter (fun t => 4 ∣ t)).image (· / 4),
    ?_, ?_⟩
  · apply dset_sums
    rw [Finset.mem_powerset]
    intro t ht
    rw [Finset.mem_filter] at ht
    rcases inS_odd t (hT t ht.1) ht.2 with h | h | h <;> simp [h]
  · intro t' ht'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
    rw [Finset.mem_filter] at ht
    exact ⟨inS_div4 t (hT t ht.1) ht.2, by rw [Nat.mul_div_cancel' ht.2]; exact ht.1⟩
  · rw [← Finset.sum_filter_add_sum_filter_not T (fun t => 4 ∣ t), add_comm]
    congr 1
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_filter] at ht
      simp [Nat.mul_div_cancel' ht.2]
    · intro t ht u hu htu
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht hu
      have h1 := Nat.mul_div_cancel' ht.2
      have h2 := Nat.mul_div_cancel' hu.2
      simp only at htu
      rw [← h1, ← h2, htu]

lemma small_inS (t : ℕ) (ht : InS t) (hlt : t < 289) :
    t ∈ ({1, 4, 9, 16, 36, 64, 144, 256} : Finset ℕ) := by
  obtain ⟨i,rfl⟩ := g_surj t ht
  have r : i < 8 := g_mono.lt_iff_lt.mp (by change g i < 289; assumption)
  interval_cases i <;> decide

lemma small_check : ∀ U ∈ ({1, 4, 9, 16, 36, 64, 144, 256} : Finset ℕ).powerset,
    ∀ s ∈ ({1, 9, 289} : Finset ℕ), (∀ t ∈ U, t < s) → U.sum id ≠ s := by
  decide +kernel

/-- No element of S is a sum of distinct smaller elements of S. -/
lemma not_sum_smaller (s : ℕ) (hs : InS s) (T : Finset ℕ) (hT : ∀ t ∈ T, InS t ∧ t < s) :
    T.sum id ≠ s := by
  induction s using Nat.strong_induction_on generalizing T with
  | _ s ih =>
    intro hsum
    have hspos := inS_pos s hs
    by_cases h4 : 4 ∣ s
    · obtain ⟨d, hd, T', hT', hsplit⟩ := split_sum T (fun t ht => (hT t ht).1)
      have hd4 : d % 4 = 0 := by omega
      have hd0 : d = 0 := by
        simp only [Dset, Finset.mem_insert, Finset.mem_singleton] at hd
        omega
      apply ih (s / 4) (by omega) (inS_div4 s hs h4) T'
      · intro t' ht'
        refine ⟨(hT' t' ht').1, ?_⟩
        have := (hT (4 * t') (hT' t' ht').2).2
        omega
      · omega
    · have hsub : T ⊆ ({1, 4, 9, 16, 36, 64, 144, 256} : Finset ℕ) := by
        intro t ht
        have h289 : s ≤ 289 := by rcases inS_odd s hs h4 with h | h | h <;> omega
        exact small_inS t (hT t ht).1 (by have := (hT t ht).2; omega)
      have hs3 : s ∈ ({1, 9, 289} : Finset ℕ) := by
        rcases inS_odd s hs h4 with h | h | h <;> simp [h]
      exact small_check T (Finset.mem_powerset.mpr hsub) s hs3 (fun t ht => (hT t ht).2) hsum

/-! ## Every square is a sum of distinct elements of S -/

/-- x is a sum of distinct elements of S. -/
def RepS (x : ℕ) : Prop := ∃ T : Finset ℕ, (∀ t ∈ T, InS t) ∧ T.sum id = x

lemma rep_step (y d : ℕ) (hd : d ∈ Dset) (hy : RepS y) : RepS (d + 4 * y) := by
  obtain ⟨T, hT, hsum⟩ := hy
  have sums : (({1, 9, 289} : Finset ℕ).powerset.image fun U => U.sum id) = Dset := by decide
  rw [← sums] at hd
  obtain ⟨U, hU, hUs⟩ := Finset.mem_image.mp hd
  have hU := Finset.mem_powerset.mp hU
  have hUodd : ∀ u ∈ U, u % 2 = 1 := by
    intro u hu
    have := hU hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> norm_num
  refine ⟨U ∪ T.image (4 * ·), ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · have := hU h
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact ⟨0, Or.inl rfl⟩
      · exact ⟨0, Or.inr (Or.inl rfl)⟩
      · exact ⟨0, Or.inr (Or.inr rfl)⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
      exact mult s (hT s hs)
  · rw [Finset.sum_union, Finset.sum_image, hUs, ← hsum, Finset.mul_sum]
    · rfl
    · intro u _ v _ huv
      simp only at huv
      omega
    · rw [Finset.disjoint_left]
      intro t htU htI
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp htI
      have := hUodd _ htU
      omega

-- The bit at n records a subset with total weight n.
def weights : List ℕ := [1, 4, 9, 16, 36, 64, 144, 256, 289, 576, 1024, 1156, 2304, 4096, 4624, 9216, 16384]

def bits : List ℕ → ℕ
  | [] => 1
  | x::l => let b := bits l; b ||| b <<< x

theorem cert : ∀ l : List ℕ, l.Nodup → ∀ n, (bits l).testBit n →
    ∃ s : Finset ℕ, (∀ x ∈ s, x ∈ l) ∧ s.sum id = n
  | [],_,0,_ => ⟨∅,by simp,by simp⟩
  | [],_,n+1,h => by simp [bits,Nat.testBit_succ] at h
  | x::l,h,n,e => by
    obtain ⟨u,v⟩ := List.nodup_cons.mp h
    simp only [bits,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at e
    rcases e with w|⟨p,w⟩
    · obtain ⟨s,r,a⟩ := cert l v _ w
      exact ⟨s,fun k hk => List.mem_cons_of_mem _ (r k hk),a⟩
    · obtain ⟨s,r,a⟩ := cert l v _ w
      refine ⟨insert x s,by simp; grind,?_⟩
      rw [Finset.sum_insert (fun hx => u (r _ hx)),a,id_eq]
      omega

theorem getRep {n : ℕ} (h : (bits weights).testBit n) : RepS n := by
  obtain ⟨s,r,a⟩ := cert weights (by decide) _ h
  have e : ∀ x ∈ weights, ∃ k < 8, x=4^k ∨ x=9*4^k ∨ x=289*4^k := by decide +kernel
  refine ⟨s,fun x hx => ?_,a⟩
  obtain ⟨k,_,p⟩ := e x (r x hx)
  exact ⟨k,p⟩

-- Duplicate the pattern 0110, selecting residues 1 and 2 modulo four.
def band : ℕ → ℕ
  | 0 => 6
  | k+1 => let b := band k; b ||| b <<< (4*2^k)

theorem onBand (k : ℕ) : ∀ n < 4*2^k, n%4=1 ∨ n%4=2 → (band k).testBit n := by
  induction k with
  | zero => decide
  | succ k ih =>
    intro n hn e
    rw [pow_succ] at hn
    simp only [band,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    by_cases h : n < 4*2^k
    · exact Or.inl (ih _ h e)
    · exact Or.inr ⟨by omega,ih _ (by omega) (by omega)⟩

theorem small (n : ℕ) (h : 4182<n) (e : n<18000) (r : n%4=1 ∨ n%4=2) : RepS n := by
  have b : (band 12 <<< 4184) &&& bits weights = band 12 <<< 4184 := by decide +kernel
  have u : (band 12 <<< 4184).testBit n = true := by
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by omega, onBand _ _ (by norm_num; omega) (by omega)⟩
  rw [← b,Nat.testBit_and,Bool.and_eq_true] at u
  exact getRep u.2

theorem big : ∀ n : ℕ, (n%4=1 ∨ n%4=2) → 4182<n → RepS n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r h
    by_cases e : n<18000
    · exact small _ h e r
    have step (d : ℕ) (hd : d ∈ Dset) (p : (n-d)%4=0)
        (q : (n-d)/4%4=1 ∨ (n-d)/4%4=2) (z : d≤290) : RepS n := by
      have u := rep_step _ _ hd (ih ((n-d)/4) (by omega) q (by omega))
      rwa [show d+4*((n-d)/4)=n by omega] at u
    rcases r with r|r
    · by_cases w : (n-1)/4%4=1 ∨ (n-1)/4%4=2
      · exact step 1 (by decide) (by omega) w (by decide)
      · exact step 9 (by decide) (by omega) (by omega) (by decide)
    · by_cases w : (n-10)/4%4=1 ∨ (n-10)/4%4=2
      · exact step 10 (by decide) (by omega) w (by decide)
      · exact step 290 (by decide) (by omega) (by omega) (by decide)

theorem rep_sq (j : ℕ) : RepS (j^2) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases h : j<65
    · have f : ∀ i < 65, (bits weights).testBit (i^2) = true := by decide +kernel
      exact getRep (f j h)
    obtain ⟨i,rfl|rfl⟩ := Nat.even_or_odd' j
    · have u := rep_step _ 0 (by decide) (ih i (by omega))
      rwa [show 0+4*i^2=(2*i)^2 by ring] at u
    · apply big
      · left; ring_nf; omega
      · nlinarith

/-! ## The greedy sequence is g -/

lemma list_nodup (n : ℕ) : ((List.range n).map g).Nodup :=
  List.Nodup.map g_mono.injective List.nodup_range

/-- Every square below g n is the sum of a subset of g(0), ..., g(n-1). -/
lemma sq_subset_sum (n m : ℕ) (hsq : IsSquare m) (hm : m < g n) :
    IsSubsetSum ((List.range n).map g) m := by
  obtain ⟨j, rfl⟩ := hsq
  obtain ⟨T, hT, hsum⟩ := rep_sq j
  rw [sq] at hsum
  set L := (List.range n).map g with hL
  have hTL : ∀ t ∈ T, t ∈ L := by
    intro t ht
    have hle : t ≤ T.sum id := by
      have := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ht
      simpa using this
    obtain ⟨k, rfl⟩ := g_surj t (hT t ht)
    have hk : k < n := g_mono.lt_iff_lt.mp (by omega)
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  refine ⟨L.filter (fun x => decide (x ∈ T)), List.filter_sublist, ?_⟩
  have hnd : (L.filter (fun x => decide (x ∈ T))).Nodup := (list_nodup n).filter _
  have hfin : (L.filter (fun x => decide (x ∈ T))).toFinset = T := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hTL x h, h⟩⟩
  have := List.sum_toFinset id hnd
  rw [hfin, List.map_id] at this
  rw [← this, hsum]

/-- g n is not the sum of a subset of g(0), ..., g(n-1). -/
lemma g_not_subset_sum (n : ℕ) : ¬ IsSubsetSum ((List.range n).map g) (g n) := by
  rintro ⟨M, hM, hsum⟩
  have hnd : M.Nodup := (list_nodup n).sublist hM
  apply not_sum_smaller (g n) (g_inS n) M.toFinset
  · intro t ht
    have htL : t ∈ (List.range n).map g := hM.subset (List.mem_toFinset.mp ht)
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp htL
    exact ⟨g_inS k, g_mono (List.mem_range.mp hk)⟩
  · rw [List.sum_toFinset id hnd, List.map_id, hsum]

lemma next_eq (n : ℕ) : next ((List.range n).map g) = g n := by
  have hmem : g n ∈ {m : ℕ | IsSquare m ∧ ¬ IsSubsetSum ((List.range n).map g) m} :=
    ⟨g_isSquare n, g_not_subset_sum n⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨g n, hmem⟩
  rintro m ⟨hsq, hns⟩
  by_contra hlt
  exact hns (sq_subset_sum n m hsq (by omega))

lemma terms_eq (n : ℕ) : terms n = (List.range n).map g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [terms, ih, next_eq, List.range_succ, List.map_append]; rfl

lemma a_eq (n : ℕ) : a n = g (n - 1) := by rw [a, terms_eq, next_eq]

/-- Barker's recurrence: a(n) = 4 a(n-3) for n > 9. -/
theorem recurrence (n : ℕ) (hn : 9 < n) : a n = 4 * a (n - 3) := by
  rw [a_eq, a_eq, show n - 1 = (n - 4) + 3 by omega, g_shift _ (by omega),
    show n - 3 - 1 = n - 4 by omega]

end OMA.S_oeis_a226076

open OMA.S_oeis_a226076 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a226076.main := by
  refine ⟨recurrence,?_⟩
  ring_nf
  ext (_|_|_|_|_|_|_|_|_|_|n) <;>
    simp [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> try norm_num [a_eq,g]
  ring

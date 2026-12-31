import OMAStatements.S_oeis_a201046

namespace OMA.S_oeis_a201046

open PowerSeries



section ChainCount

/-- The number of sequences w_1, ..., w_L of elements of s continuing v with R between consecutive
entries (v, w_1), (w_1, w_2), .... -/
def chainCnt {α : Type*} (s : Finset α) (R : α → α → Prop) [DecidableRel R] : ℕ → α → ℕ
  | 0, _ => 1
  | L + 1, v => ∑ w ∈ s.filter (R v ·), chainCnt s R L w

lemma card_piFinset_cons {α : Type*} [DecidableEq α] (s : Finset α) {L : ℕ}
    (P : (Fin (L + 1) → α) → Prop) [DecidablePred P] :
    ((Fintype.piFinset fun _ : Fin (L + 1) => s).filter P).card =
      ∑ v ∈ s, ((Fintype.piFinset fun _ : Fin L => s).filter (fun y => P (Fin.cons v y))).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (L + 1) → α => x 0) (t := s)
    (fun x hx => by
      simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hx
      exact hx.1 0)]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  symm
  apply Finset.card_bij (fun y _ => (Fin.cons v y : Fin (L + 1) → α))
  · intro y hy
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hy ⊢
    refine ⟨⟨fun i => ?_, hy.2⟩, by simp⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hv
    · simpa using hy.1 j
  · intro y₁ _ y₂ _ e
    simpa using congrArg Fin.tail e
  · intro x hx
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hx
    obtain ⟨⟨hmem, hp⟩, h0⟩ := hx
    refine ⟨Fin.tail x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => hmem i.succ, ?_⟩
      rw [← h0, Fin.cons_self_tail]
      exact hp
    · show Fin.cons v (Fin.tail x) = x
      rw [← h0, Fin.cons_self_tail]

lemma chain_cons {α : Type*} (R : α → α → Prop) {L : ℕ} (v : α) (y : Fin (L + 1) → α) :
    (∀ i : Fin (L + 1), R ((Fin.cons v y : Fin (L + 2) → α) i.castSucc)
      ((Fin.cons v y : Fin (L + 2) → α) i.succ)) ↔
      R v (y 0) ∧ ∀ i : Fin L, R (y i.castSucc) (y i.succ) := by
  rw [Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one,
    Fin.castSucc_succ, Fin.cons_succ]

/-- The sequences continuing v, as a filtered piFinset. -/
lemma cnt_from {α : Type*} [DecidableEq α] (s : Finset α) (R : α → α → Prop) [DecidableRel R] :
    ∀ (L : ℕ) (v : α), ((Fintype.piFinset fun _ : Fin L => s).filter
      (fun y => ∀ i : Fin L, R ((Fin.cons v y : Fin (L + 1) → α) i.castSucc)
        ((Fin.cons v y : Fin (L + 1) → α) i.succ))).card = chainCnt s R L v
  | 0, v => by
    rw [chainCnt]
    have hu : (Fintype.piFinset fun _ : Fin 0 => s) = {Fin.elim0} := by
      ext g
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _
        funext i
        exact i.elim0
      · intro _ i
        exact i.elim0
    rw [hu, Finset.filter_singleton]
    simp
  | L + 1, v => by
    rw [chainCnt, Finset.sum_filter, card_piFinset_cons]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    simp only [chain_cons, Fin.cons_zero]
    by_cases hw : R v w
    · rw [if_pos hw, ← cnt_from s R L w]
      congr 1
      ext z
      simp only [Finset.mem_filter, hw, true_and]
    · rw [if_neg hw, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z _ hz
      exact hw hz.1

/-- Arrays with R between consecutive entries, counted through chainCnt. -/
theorem card_chain {α : Type*} [DecidableEq α] (s : Finset α) (R : α → α → Prop) [DecidableRel R]
    (L : ℕ) : ((Fintype.piFinset fun _ : Fin (L + 1) => s).filter
      (fun x => ∀ i : Fin L, R (x i.castSucc) (x i.succ))).card = ∑ v ∈ s, chainCnt s R L v := by
  rw [card_piFinset_cons]
  exact Finset.sum_congr rfl (fun v _ => cnt_from s R L v)

end ChainCount

section DiffCount

variable (n : ℕ)

/-- Entries in -n..n with consecutive differences in -n..n. -/
def Rd (v w : ℤ) : Prop := -(n : ℤ) ≤ w - v ∧ w - v ≤ n

instance : DecidableRel (Rd n) := fun v w => by unfold Rd; infer_instance

/-- The continuations from x and from -x are equally many (reflection). -/
lemma cnt_neg : ∀ (L : ℕ) (x : ℤ),
    chainCnt (Finset.Icc (-(n : ℤ)) n) (Rd n) L (-x) = chainCnt (Finset.Icc (-(n : ℤ)) n) (Rd n) L x
  | 0, x => rfl
  | L + 1, x => by
    rw [chainCnt, chainCnt]
    apply Finset.sum_nbij' (fun w : ℤ => -w) (fun w : ℤ => -w)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_Icc] at hw ⊢
      unfold Rd at hw ⊢
      omega
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_Icc] at hw ⊢
      unfold Rd at hw ⊢
      omega
    · intro w _
      simp
    · intro w _
      simp
    · intro w _
      exact (cnt_neg L w).symm

lemma filter_Rd (x : ℤ) (h0 : 0 ≤ x) :
    (Finset.Icc (-(n : ℤ)) n).filter (Rd n x ·) = Finset.Icc (x - n) n := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_Icc]
  unfold Rd
  omega

/-- A sum over Icc 0 n as a sum over range. -/
lemma sum_Icc_zero (g : ℤ → ℚ) :
    ∑ w ∈ Finset.Icc (0 : ℤ) n, g w = ∑ u ∈ Finset.range (n + 1), g u := by
  apply Finset.sum_nbij' (fun w : ℤ => w.toNat) (fun u : ℕ => (u : ℤ))
  · intro w hw
    simp only [Finset.mem_Icc] at hw
    simp only [Finset.mem_range]
    omega
  · intro u hu
    simp only [Finset.mem_range] at hu
    simp only [Finset.mem_Icc]
    omega
  · intro w hw
    simp only [Finset.mem_Icc] at hw
    simp only [Int.toNat_of_nonneg hw.1]
  · intro u _
    simp
  · intro w hw
    simp only [Finset.mem_Icc] at hw
    simp only [Int.toNat_of_nonneg hw.1]

/-- A sum over Icc (x - n) (-1) as a sum over range. -/
lemma sum_Icc_neg (g : ℤ → ℚ) (x : ℤ) (hx : x ≤ n) :
    ∑ w ∈ Finset.Icc (x - n) (-1), g w = ∑ u ∈ Finset.range (n - x).toNat, g (-(u + 1 : ℤ)) := by
  apply Finset.sum_nbij' (fun w : ℤ => (-w - 1).toNat) (fun u : ℕ => -((u : ℤ) + 1))
  · intro w hw
    simp only [Finset.mem_Icc] at hw
    simp only [Finset.mem_range]
    omega
  · intro u hu
    simp only [Finset.mem_range] at hu
    simp only [Finset.mem_Icc]
    omega
  · intro w hw
    simp only [Finset.mem_Icc] at hw
    omega
  · intro u _
    omega
  · intro w hw
    simp only [Finset.mem_Icc] at hw
    congr 1
    omega

/-- The split of the continuations of 0 ≤ x ≤ n into entries ≥ 0 and entries < 0. -/
lemma cnt_split (L : ℕ) (x : ℤ) (h0 : 0 ≤ x) (hx : x ≤ n) (g : ℤ → ℚ)
    (hg : ∀ w : ℤ, |w| ≤ n → (chainCnt (Finset.Icc (-(n : ℤ)) n) (Rd n) L w : ℚ) = g |w|) :
    (chainCnt (Finset.Icc (-(n : ℤ)) n) (Rd n) (L + 1) x : ℚ) =
      ∑ u ∈ Finset.range (n + 1), g u + ∑ u ∈ Finset.range (n - x).toNat, g (u + 1 : ℤ) := by
  rw [chainCnt, filter_Rd n x h0]
  push_cast
  have hsplit : Finset.Icc (x - n) n = Finset.Icc (x - n) (-1) ∪ Finset.Icc 0 (n : ℤ) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc (x - n) (-1)) (Finset.Icc 0 (n : ℤ)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj, add_comm]
  congr 1
  · rw [sum_Icc_zero n (fun w => (chainCnt (Finset.Icc (-(n : ℤ)) n) (Rd n) L w : ℚ))]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [Finset.mem_range] at hu
    rw [hg u (by rw [abs_of_nonneg (by positivity)]; omega), abs_of_nonneg (by positivity)]
  · rw [sum_Icc_neg n (fun w => (chainCnt (Finset.Icc (-(n : ℤ)) n) (Rd n) L w : ℚ)) x hx]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [Finset.mem_range] at hu
    rw [hg _ (by rw [abs_le]; constructor <;> omega),
      abs_of_neg (by omega : -((u : ℤ) + 1) < 0), neg_neg]

/-- The total over -n..n from the values on 0..n. -/
lemma total_split (L : ℕ) (g : ℤ → ℚ)
    (hg : ∀ w : ℤ, |w| ≤ n → (chainCnt (Finset.Icc (-(n : ℤ)) n) (Rd n) L w : ℚ) = g |w|) :
    (∑ v ∈ Finset.Icc (-(n : ℤ)) n, (chainCnt (Finset.Icc (-(n : ℤ)) n) (Rd n) L v : ℚ)) =
      2 * ∑ u ∈ Finset.range (n + 1), g u - g 0 := by
  have hsplit : Finset.Icc (-(n : ℤ)) n = Finset.Icc (-(n : ℤ)) (-1) ∪ Finset.Icc 0 (n : ℤ) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc (-(n : ℤ)) (-1)) (Finset.Icc 0 (n : ℤ)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  have hunion : ∑ v ∈ Finset.Icc (-(n : ℤ)) n, (chainCnt (Finset.Icc (-(n : ℤ)) n) (Rd n) L v : ℚ) =
      ∑ v ∈ Finset.Icc (-(n : ℤ)) (-1), (chainCnt (Finset.Icc (-(n : ℤ)) n) (Rd n) L v : ℚ) +
        ∑ v ∈ Finset.Icc 0 (n : ℤ), (chainCnt (Finset.Icc (-(n : ℤ)) n) (Rd n) L v : ℚ) := by
    rw [← Finset.sum_union hdisj, ← hsplit]
  have hpos : ∑ v ∈ Finset.Icc 0 (n : ℤ), (chainCnt (Finset.Icc (-(n : ℤ)) n) (Rd n) L v : ℚ) =
      ∑ u ∈ Finset.range (n + 1), g u := by
    rw [sum_Icc_zero n (fun w => (chainCnt (Finset.Icc (-(n : ℤ)) n) (Rd n) L w : ℚ))]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [Finset.mem_range] at hu
    rw [hg u (by rw [abs_of_nonneg (by positivity)]; omega), abs_of_nonneg (by positivity)]
  have hneg :
      ∑ v ∈ Finset.Icc (-(n : ℤ)) (-1), (chainCnt (Finset.Icc (-(n : ℤ)) n) (Rd n) L v : ℚ) =
        ∑ u ∈ Finset.range (n + 1), g u - g 0 := by
    have he : Finset.Icc (-(n : ℤ)) (-1) = Finset.Icc (0 - (n : ℤ)) (-1) := by rw [zero_sub]
    rw [he, sum_Icc_neg n _ 0 (by positivity), show ((n : ℤ) - 0).toNat = n by simp,
      Finset.sum_range_succ' (fun u : ℕ => g u)]
    simp only [Nat.cast_zero, add_sub_cancel_right]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [Finset.mem_range] at hu
    rw [hg _ (by rw [abs_le]; constructor <;> omega), abs_of_neg (by omega)]
    push_cast
    ring_nf
  rw [hunion, hpos, hneg]
  ring

lemma cnt_abs (L : ℕ) (w : ℤ) :
    chainCnt (Finset.Icc (-(n : ℤ)) n) (Rd n) L w =
      chainCnt (Finset.Icc (-(n : ℤ)) n) (Rd n) L |w| := by
  rcases abs_choice w with h | h <;> rw [h]
  exact (cnt_neg n L w).symm

omit n in
lemma sum_shift (g S : ℚ → ℚ) (hS : ∀ m : ℕ, ∑ u ∈ Finset.range (m + 1), g (u : ℚ) = S m) (M : ℕ) :
    ∑ u ∈ Finset.range M, g ((u : ℚ) + 1) = S M - g 0 := by
  have e := hS M
  rw [Finset.sum_range_succ'] at e
  push_cast at e
  linarith

/-- One level of the recursion: if the continuations of length L from w are g(|w|), and S is the
antiderivative of g, the continuations of length L + 1 from w are S(n) + S(n - |w|) - g(0). -/
lemma level_step (L : ℕ) (g g' S : ℚ → ℚ)
    (hg : ∀ w : ℤ, |w| ≤ n →
      (chainCnt (Finset.Icc (-(n : ℤ)) n) (Rd n) L w : ℚ) = g ((|w| : ℤ) : ℚ))
    (hS : ∀ m : ℕ, ∑ u ∈ Finset.range (m + 1), g (u : ℚ) = S m)
    (hg' : ∀ x : ℚ, g' x = S n + S (n - x) - g 0) :
    ∀ w : ℤ, |w| ≤ n →
      (chainCnt (Finset.Icc (-(n : ℤ)) n) (Rd n) (L + 1) w : ℚ) = g' ((|w| : ℤ) : ℚ) := by
  intro w hw
  rw [cnt_abs n (L + 1) w, cnt_split n L |w| (abs_nonneg w) hw (fun x : ℤ => g (x : ℚ)) hg]
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_one]
  rw [hS n, sum_shift g S hS, hg']
  have hc : ((((n : ℤ) - |w|).toNat : ℕ) : ℚ) = (n : ℚ) - ((|w| : ℤ) : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  rw [hc]
  ring

end DiffCount

/-- Backward differences recover the counts from their prefix sums. -/
def deltaP (S : ℚ → ℚ) (x : ℚ) := S x - S (x - 1)

lemma prefix_sum {S : ℚ → ℚ} (h : S (-1) = 0) (m : ℕ) :
    ∑ u ∈ Finset.range (m+1), deltaP S u = S m := by
  induction m with
  | zero => simp [deltaP,h]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp [deltaP]

def prefix_count (n L : ℕ) (S : ℚ → ℚ) : Prop :=
  S (-1) = 0 ∧ ∀ w : ℤ, |w| ≤ n →
    (chainCnt (Finset.Icc (-(n : ℤ)) n) (Rd n) L w : ℚ) = deltaP S (|w| : ℤ)

lemma stepP {n L : ℕ} {S : ℚ → ℚ} (h : prefix_count n L S)
    (T : ℚ → ℚ) (ht : T (-1) = 0)
    (hd : ∀ x, deltaP T x = S n + S (n - x) - deltaP S 0) :
    prefix_count n (L+1) T :=
  ⟨ht, level_step n L _ _ S h.2 (prefix_sum h.1) hd⟩

/- The factor M + 1 enforces the boundary value of every prefix polynomial. -/
def S0 (_N M : ℚ) : ℚ := M + 1

def S1 (N M : ℚ) : ℚ :=
  (M + 1) * (4*N + 2
    + M*(-1)) / 2

def S2 (N M : ℚ) : ℚ :=
  (M + 1) * (18*N^2 + 18*N + 6
    + M*(-3*N - 2)
    + M^2*(-1)) / 6

def S3 (N M : ℚ) : ℚ :=
  (M + 1) * (112*N^3 + 168*N^2 + 104*N + 24
    + M*(-18*N^2 - 22*N - 10)
    + M^2*(-8*N - 3)
    + M^3*(1)) / 24

def S4 (N M : ℚ) : ℚ :=
  (M + 1) * (870*N^4 + 1740*N^3 + 1530*N^2 + 660*N + 120
    + M*(-140*N^3 - 240*N^2 - 170*N - 46)
    + M^2*(-60*N^2 - 55*N - 19)
    + M^3*(5*N + 4)
    + M^4*(1)) / 120

def S5 (N M : ℚ) : ℚ :=
  (M + 1) * (8112*N^5 + 20280*N^4 + 23040*N^3 + 14280*N^2 + 4848*N + 720
    + M*(-1305*N^4 - 2890*N^3 - 2805*N^2 - 1352*N - 288)
    + M^2*(-560*N^3 - 795*N^2 - 493*N - 106)
    + M^3*(45*N^2 + 63*N + 31)
    + M^4*(12*N + 4)
    + M^5*(-1)) / 720

def S6 (N M : ℚ) : ℚ :=
  (M + 1) * (88242*N^6 + 264726*N^5 + 368130*N^4 + 295050*N^3 + 143388*N^2 + 39984*N + 5040
    + M*(-14196*N^5 - 38535*N^4 - 47390*N^3 - 31941*N^2 - 11914*N - 1980)
    + M^2*(-6090*N^4 - 11690*N^3 - 10164*N^2 - 4298*N - 778)
    + M^3*(490*N^3 + 924*N^2 + 693*N + 204)
    + M^4*(126*N^2 + 112*N + 41)
    + M^5*(-7*N - 6)
    + M^6*(-1)) / 5040

theorem a_eq (n : ℕ) :
    a n = ∑ v ∈ Finset.Icc (-(n : ℤ)) n, chainCnt (Finset.Icc (-(n : ℤ)) n) (Rd n) 6 v :=
  card_chain _ (Rd n) 6

/-- Hardin's polynomial, for every n. -/
theorem poly (n : ℕ) : (a n : ℚ) = 17141 / 630 * (n : ℚ) ^ 7 + 17141 / 180 * (n : ℚ) ^ 6
    + 28177 / 180 * (n : ℚ) ^ 5 + 2759 / 18 * (n : ℚ) ^ 4 + 17299 / 180 * (n : ℚ) ^ 3
    + 6929 / 180 * (n : ℚ) ^ 2 + 1921 / 210 * (n : ℚ) + 1 := by
  have h0 : prefix_count n 0 (S0 n) := by
    refine ⟨by simp [S0], fun w _ => ?_⟩
    simp only [chainCnt,Nat.cast_one,deltaP,S0]
    ring
  have h1 := stepP h0 (S1 n) (by simp [S1])
    (by intro x; simp only [deltaP, S1, S0]; ring)
  have h2 := stepP h1 (S2 n) (by simp [S2])
    (by intro x; simp only [deltaP, S2, S1]; ring)
  have h3 := stepP h2 (S3 n) (by simp [S3])
    (by intro x; simp only [deltaP, S3, S2]; ring)
  have h4 := stepP h3 (S4 n) (by simp [S4])
    (by intro x; simp only [deltaP, S4, S3]; ring)
  have h5 := stepP h4 (S5 n) (by simp [S5])
    (by intro x; simp only [deltaP, S5, S4]; ring)
  have h6 := stepP h5 (S6 n) (by simp [S6])
    (by intro x; simp only [deltaP, S6, S5]; ring)
  rw [a_eq]
  push_cast
  rw [total_split n 6 (fun x : ℤ => deltaP (S6 n) x) h6.2]
  simp only [Int.cast_natCast, Int.cast_zero]
  rw [prefix_sum h6.1 n]
  simp only [deltaP, S6]
  ring

end OMA.S_oeis_a201046

open PowerSeries OMA.S_oeis_a201046 in
theorem OMA.solution : type_of% @OMA.S_oeis_a201046.main := by
  have recn (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
    qify
    simp (disch := omega) only [poly, Nat.cast_sub, Nat.cast_ofNat]
    ring
  refine ⟨?_, recn⟩
  set A : ℤ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) with hA
  have e1 : A * (1 - X) ^ 8 =
      A - C 8 * (A * X ^ 1) + C 28 * (A * X ^ 2) - C 56 * (A * X ^ 3) + C 70 * (A * X ^ 4)
        - C 56 * (A * X ^ 5) + C 28 * (A * X ^ 6) - C 8 * (A * X ^ 7) + A * X ^ 8 := by
    simp only [map_ofNat]; ring
  have e2 : (X * (577 + 13365 * X + 54657 * X ^ 2 + 54531 * X ^ 3 + 13449 * X ^ 4 + 541 * X ^ 5 + 9 * X ^ 6 - X ^ 7) : ℤ⟦X⟧) =
      X ^ 1 * C 577 + X ^ 2 * C 13365 + X ^ 3 * C 54657 + X ^ 4 * C 54531 + X ^ 5 * C 13449
        + X ^ 6 * C 541 + X ^ 7 * C 9 - X ^ 8 := by
    simp only [map_ofNat]; ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = if k = 0 then (0 : ℤ) else a k := fun k => by rw [hA, coeff_mk]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> simp only [Nat.reduceSub,Nat.reduceLeDiff,Nat.reduceEqDiff,if_true,if_false] <;> qify <;> try simp only [poly]
    all_goals norm_num
  · simp (disch := omega) only [if_pos,if_neg]
    rw [recn n (by omega)]
    ring

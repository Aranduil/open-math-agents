import OMAStatements.S_oeis_a297999

-- Proof. With a(0) = 1, a(1) = 2, a(n+2) = 2 b(n+2) + (n+2) - b(n+1), the state is
-- st k = (b k, b (k+1), {a 0, ..., a (k+1)}). Every integer strictly between b k and b (k+1) is an
-- a-value of index <= k, b (k+1) is not, and a (n+1) - a n = 2 D n - D (n-1) + 1 for n >= 2, where
-- D k = b (k+1) - b k. Three consecutive a-values are impossible, which gives D <= 3.
-- So 0 <= a-gap <= 6, and a-gap d at index p + 1 (p >= 1) comes from the pair (D p, D (p+1)) with
-- 2 D (p+1) + 1 - D p = d. A window of D determines the a-values above it and hence the b-gaps
-- strictly between them (der). If a window occurs infinitely often, so do its derived windows,
-- its factors, and one of its three one-letter extensions. A finite search over extensions of the empty window, checked by decide, then shows that
-- every pair needed for d = 0, ..., 6 occurs infinitely often.

namespace P297999

open OMA.S_oeis_a297999

theorem b0 : b 0 = 3 := rfl

theorem b1 : b 1 = 4 := rfl

theorem a0 : a 0 = 1 := rfl

theorem a1 : a 1 = 2 := rfl

theorem a_ss (n : ℕ) : a (n + 2) = 2 * b (n + 2) + (n + 2) - b (n + 1) := rfl

theorem A_mem (k m : ℕ) : m ∈ (st k).2.2 ↔ ∃ i, i < k + 2 ∧ a i = m := by
  have h : (st k).2.2 = (Finset.range (k+2)).image a := by
    induction k with
    | zero =>
      change ({1,2} : Finset ℕ) = (Finset.range 2).image a
      simp [show Finset.range 2 = {0,1} by decide,a0,a1]
    | succ k ih =>
      change insert (a (k+2)) (st k).2.2 = (Finset.range (k+2+1)).image a
      rw [ih,@Finset.range_add_one (k+2),Finset.image_insert]
  simp [h]

theorem b_sInf (k : ℕ) :
    b (k + 2) = sInf {m : ℕ | b (k + 1) < m ∧ m ∉ (st k).2.2} := rfl

theorem char (k : ℕ) : b k < b (k + 1) ∧ (∀ i, i < k + 1 → a i ≠ b (k + 1)) ∧
    (∀ m, b k < m → m < b (k + 1) → ∃ i, i < k + 1 ∧ a i = m) := by
  cases k with
  | zero =>
    rw [b0, b1]
    refine ⟨by norm_num, fun i hi => ?_, fun m h1 h2 => by omega⟩
    interval_cases i
    rw [a0]
    norm_num
  | succ k =>
    have hne : {m : ℕ | b (k + 1) < m ∧ m ∉ (st k).2.2}.Nonempty := by
      refine ⟨b (k + 1) + (st k).2.2.sup id + 1, ?_⟩
      simp only [Set.mem_setOf_eq]
      refine ⟨by omega, fun h => ?_⟩
      have := Finset.le_sup (f := id) h
      simp only [id] at this
      omega
    have hmem := Nat.sInf_mem hne
    rw [← b_sInf] at hmem
    simp only [Set.mem_setOf_eq] at hmem
    obtain ⟨h1, h2⟩ := hmem
    refine ⟨h1, fun i hi hai => h2 ((A_mem k _).2 ⟨i, hi, hai⟩), fun m hm1 hm2 => ?_⟩
    have hm : m ∉ {m : ℕ | b (k + 1) < m ∧ m ∉ (st k).2.2} :=
      Nat.notMem_of_lt_sInf (by rw [← b_sInf]; exact hm2)
    by_contra hcon
    apply hm
    simp only [Set.mem_setOf_eq]
    exact ⟨hm1, fun hT => hcon ((A_mem k m).1 hT)⟩

theorem hlt (k : ℕ) : b k < b (k + 1) := (char k).1

theorem hnot (k i : ℕ) (hi : i < k + 1) : a i ≠ b (k + 1) := (char k).2.1 i hi

theorem hcov (k m : ℕ) (h1 : b k < m) (h2 : m < b (k + 1)) : ∃ i, i < k + 1 ∧ a i = m :=
  (char k).2.2 m h1 h2

theorem bmono : StrictMono b := strictMono_nat_of_lt_succ hlt

theorem b_ge (k : ℕ) : k + 3 ≤ b k := by
  induction k with
  | zero => rw [b0]
  | succ k ih => have := hlt k; omega

theorem aZ (n : ℕ) : (a (n + 2) : ℤ) = 2 * b (n + 2) + (n + 2) - b (n + 1) := by
  have : b (n + 1) < b (n + 2) := hlt (n + 1)
  rw [a_ss, Nat.cast_sub (by omega)]
  push_cast
  ring

theorem ltI (k k1 : ℕ) (h : k1 = k + 1) : b k < b k1 := by
  subst h
  exact hlt k

theorem aI (n1 n2 : ℕ) (h : n2 = n1 + 1) (hn : 2 ≤ n2) :
    (a n2 : ℤ) = 2 * b n2 + n2 - b n1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n1 = m + 1 := ⟨n1 - 1, by omega⟩
  subst h
  have e := aZ m
  rw [show m + 2 = m + 1 + 1 from rfl] at e
  push_cast at e ⊢
  linarith

theorem gapI (n1 n2 n3 : ℕ) (h2 : n2 = n1 + 1) (h3 : n3 = n2 + 1) (hn : 2 ≤ n2) :
    (a n3 : ℤ) = a n2 + 2 * (b n3 : ℤ) - 3 * b n2 + b n1 + 1 := by
  have e1 := aI n1 n2 h2 hn
  have e2 := aI n2 n3 h3 (by omega)
  have e3 : (n3 : ℤ) = n2 + 1 := by rw [h3]; push_cast; ring
  rw [e1, e2, e3]
  ring

-- Each covered value in a long gap has the form b(i+1+1)+i+2+δ,
-- with 1 ≤ δ ≤ 3 by induction. Neighbouring values force neighbouring indices.
theorem D3 (k : ℕ) : b (k+1) ≤ b k+3 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_contra! H
    have hb := b_ge k
    have covered (m : ℕ) (u : b k < m) (v : m < b (k+1)) :
        ∃ i, i+1 < k ∧ a (i+2) = m := by
      obtain ⟨_|_|i,hi,e⟩ := hcov k m u v
      · rw [a0] at e; omega
      · rw [a1] at e; omega
      exact ⟨i,by omega,e⟩
    have val (i : ℕ) : a (i+2) = 2*b (i+1+1) + (i+2) - b (i+1) := rfl
    have near (i j : ℕ) (hi : i+1 < k) (hj : j+1 < k)
        (e : a (j+2) = a (i+2)+1) : j = i+1 := by
      rw [val,val] at e
      have := ih (i+1) hi
      have := ih (j+1) hj
      have := hlt (i+1)
      have := hlt (j+1)
      rcases lt_trichotomy j i with h|rfl|h
      · have := bmono (show j+1+1 < i+1+1 by omega)
        omega
      · omega
      · by_contra r
        have := hlt (i+1+1)
        have := bmono (show i+1+1+1 < j+1+1 by omega)
        omega
    obtain ⟨i,hi,e⟩ := covered (b k+1) (by omega) (by omega)
    obtain ⟨j,hj,f⟩ := covered (b k+2) (by omega) (by omega)
    obtain ⟨l,hl,g⟩ := covered (b k+3) (by omega) (by omega)
    obtain rfl := near i j hi hj (by omega)
    obtain rfl := near (i+1) l hj hl (by omega)
    rw [val] at e f g
    have w := ih (i+1) hi
    have u := hlt (i+1)
    have v := hlt (i+1+1)
    have z := hlt (i+1+1+1)
    simp only [Nat.add_assoc,Nat.reduceAdd] at w u v z e f g
    omega

theorem D3I (k k1 : ℕ) (h : k1 = k + 1) : b k1 ≤ b k + 3 := by
  subst h
  exact D3 k

theorem astep (n : ℕ) (hn : 1 ≤ n) : a n ≤ a (n + 1) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · show a 1 ≤ a 2
    have e : a 2 = 2 * b 2 + 2 - b 1 := rfl
    have := ltI 1 2 rfl
    rw [a1, e]
    omega
  · have g := gapI (n - 1) n (n + 1) (by omega) (by omega) hn2
    have d0 := D3I (n - 1) n (by omega)
    have d1 := ltI n (n + 1) (by omega)
    omega

theorem amono (p q : ℕ) (hp : 1 ≤ p) (hpq : p ≤ q) : a p ≤ a q := by
  induction q, hpq using Nat.le_induction with
  | base => exact le_rfl
  | succ q hq ih => exact le_trans ih (astep q (by omega))

theorem ab (n : ℕ) (hn : 2 ≤ n) : b n + n ≤ a n := by
  have e := aI (n - 1) n (by omega) hn
  have d1 := ltI (n - 1) n (by omega)
  omega

theorem apos (n : ℕ) : 1 ≤ a n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · rw [a0]
    · rw [a1]; norm_num
  · have := ab n h
    omega

theorem idx (M i : ℕ) (h : a M < a i) : M < i := by
  by_contra hle
  push_neg at hle
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have := apos M
    rw [a0] at h
    omega
  · have := amono i M hpos hle
    omega

theorem disj (n j : ℕ) : a n ≠ b j := by
  intro h
  have hbj := b_ge j
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · rw [a0] at h; omega
    · rw [a1] at h; omega
  · rcases j with _ | j
    · have := ab n hn
      have := b_ge n
      rw [b0] at h
      omega
    · rcases Nat.lt_or_ge n (j + 1) with hnj | hnj
      · exact hnot j n hnj h
      · have h1 := ab n hn
        have h2 : b (j + 1) ≤ b n := bmono.monotone (by omega)
        omega


/-- The gaps of b. -/
noncomputable def D (k : ℕ) : ℕ := b (k + 1) - b k

theorem D_eqI (k k1 : ℕ) (h : k1 = k + 1) : b k1 = b k + D k := by
  subst h
  unfold D
  have := hlt k
  omega

theorem D_ge (k : ℕ) : 1 ≤ D k := by
  unfold D
  have := hlt k
  omega

theorem D_le (k : ℕ) : D k ≤ 3 := by
  unfold D
  have := D3 k
  omega

theorem b2 : b 2 = 5 := by
  have h12 : b 1 < b 2 := hlt 1
  rw [b1] at h12
  by_contra hne
  obtain ⟨i, hi, hai⟩ := hcov 1 5 (by rw [b1]; norm_num) (by show 5 < b 2; omega)
  interval_cases i
  · rw [a0] at hai; omega
  · rw [a1] at hai; omega

theorem agap (p : ℕ) (hp : 1 ≤ p) : a (p + 2) = a (p + 1) + (2 * D (p + 1) + 1 - D p) := by
  have g := gapI p (p + 1) (p + 2) rfl rfl (by omega)
  have e1 := D_eqI p (p + 1) rfl
  have e2 := D_eqI (p + 1) (p + 2) rfl
  have h1 := D_le p
  have h2 := D_ge (p + 1)
  omega

theorem agapI (p p1 n1 n2 : ℕ) (h1 : p1 = p + 1) (h2 : n1 = p + 1) (h3 : n2 = p + 2)
    (hp : 1 ≤ p) : a n2 = a n1 + (2 * D p1 + 1 - D p) := by
  subst h1 h2 h3
  exact agap p hp

theorem agap_le6 (n : ℕ) : a (n + 1) ≤ a n + 6 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · show a 1 ≤ a 0 + 6
      rw [a0, a1]
      norm_num
    · show 2 * b 2 + 2 - b 1 ≤ a 1 + 6
      rw [a1, b1, b2]
  · have e := agapI (n - 1) n n (n + 1) (by omega) (by omega) (by omega) (by omega)
    have h1 := D_le n
    have h2 := D_ge (n - 1)
    omega

/-- The window of length L of D starting at p. -/
noncomputable def win (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | L + 1 => D p :: win (p + 1) L

theorem win_len (p L : ℕ) : (win p L).length = L := by
  induction L generalizing p with
  | zero => rfl
  | succ L ih => simp [win, ih]

theorem win_add (p m l : ℕ) : win p (m + l) = win p m ++ win (p + m) l := by
  induction m generalizing p with
  | zero => simp [win]
  | succ m ih =>
    rw [show m + 1 + l = (m + l) + 1 by omega]
    simp only [win, List.cons_append]
    rw [ih (p + 1), show p + 1 + m = p + (m + 1) by omega]

theorem win_rep (q c n : ℕ) (h : ∀ j, j < n → D (q + j) = c) : win q n = List.replicate n c := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [win, List.replicate_succ]
    rw [ih (q + 1) (fun j hj => by rw [show q + 1 + j = q + (j + 1) by omega]; exact h (j + 1) (by omega))]
    have := h 0 (by omega)
    simp only [Nat.add_zero] at this
    rw [this]

/-- The a-gaps determined by a window of D. -/
def gl : List ℕ → List ℕ
  | x :: y :: r => (2 * y + 1 - x) :: gl (y :: r)
  | _ => []

/-- The gaps between the b-values strictly inside the a-range, computed from the a-gaps;
`pd` is the distance from the last b-value seen to the current a-value. -/
def dv : Option ℕ → List ℕ → List ℕ
  | _, [] => []
  | pd, g :: r =>
    if g = 0 then dv pd r
    else if g = 1 then dv (pd.map (· + 1)) r
    else pd.elim [] (fun d => [d + 1]) ++ List.replicate (g - 2) 1 ++ dv (some 1) r

/-- The derived window. -/
def der (w : List ℕ) : List ℕ := dv none (gl w)

theorem gl_win (p L : ℕ) :
    gl (win p (L + 2)) = (2 * D (p + 1) + 1 - D p) :: gl (win (p + 1) (L + 1)) := rfl

theorem dv_zero (pd : Option ℕ) (r : List ℕ) : dv pd (0 :: r) = dv pd r := by
  simp [dv]

theorem dv_one_some (d : ℕ) (r : List ℕ) : dv (some d) (1 :: r) = dv (some (d + 1)) r := by
  simp [dv]

theorem dv_one_none (r : List ℕ) : dv none (1 :: r) = dv none r := by
  simp [dv]

theorem dv_big_some (d g : ℕ) (r : List ℕ) (hg : 2 ≤ g) :
    dv (some d) (g :: r) = (d + 1) :: (List.replicate (g - 2) 1 ++ dv (some 1) r) := by
  simp [dv, show g ≠ 0 by omega, show g ≠ 1 by omega]

theorem dv_big_none (g : ℕ) (r : List ℕ) (hg : 2 ≤ g) :
    dv none (g :: r) = List.replicate (g - 2) 1 ++ dv (some 1) r := by
  simp [dv, show g ≠ 0 by omega, show g ≠ 1 by omega]

theorem cover (m : ℕ) (hm : 3 ≤ m) (h : ∀ i, a i ≠ m) : ∃ j, b j = m := by
  have hex : ∃ k, m < b (k + 1) := ⟨m, by have := b_ge (m + 1); omega⟩
  obtain ⟨k0, hk0, hmin⟩ : ∃ k0, m < b (k0 + 1) ∧ ∀ k, k < k0 → ¬ m < b (k + 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hk0' : b k0 ≤ m := by
    rcases Nat.eq_zero_or_pos k0 with h0 | hpos
    · rw [h0, b0]
      omega
    · have := hmin (k0 - 1) (by omega)
      rw [show k0 - 1 + 1 = k0 by omega] at this
      omega
  rcases Nat.eq_or_lt_of_le hk0' with e | hlt'
  · exact ⟨k0, e⟩
  · obtain ⟨i, -, hi⟩ := hcov k0 m hlt' hk0
    exact absurd hi (h i)

theorem bv (p m : ℕ) (hp : 1 ≤ p) (h1 : a (p + 1) < m) (h2 : m < a (p + 2)) :
    ∃ j, b j = m := by
  have hab := ab (p + 1) (by omega)
  have hbg := b_ge (p + 1)
  apply cover m (by omega)
  intro i hi
  rcases Nat.lt_or_ge i (p + 2) with h | h
  · rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [a0] at hi
      omega
    · have := amono i (p + 1) hpos (by omega)
      omega
  · have := amono (p + 2) i (by omega) h
    omega

theorem nextb (k v : ℕ) (h1 : b k < v) (hv : ∃ j, b j = v)
    (h2 : ∀ m, b k < m → m < v → ∀ j, b j ≠ m) : b (k + 1) = v := by
  obtain ⟨i, rfl⟩ := hv
  have hki : k < i := bmono.lt_iff_lt.1 h1
  have := bmono.monotone (show k + 1 ≤ i by omega)
  by_contra hne
  exact h2 (b (k + 1)) (hlt k) (by omega) (k + 1) rfl

theorem consec (k u g : ℕ) (hk : b k = u) (h : ∀ j, j ≤ g → ∃ i, b i = u + j) :
    ∀ j, j ≤ g → b (k + j) = u + j := by
  intro j
  induction j with
  | zero => intro _; simpa using hk
  | succ j ih =>
    intro hj
    have e := ih (by omega)
    rw [← Nat.add_assoc]
    apply nextb (k + j) (u + (j + 1)) (by omega) (h (j + 1) hj)
    intro m hm1 hm2 i hi
    omega

/-- The run of b-values between a (p+1) and a (p+2), starting at the b-index k. -/
theorem run (p k g : ℕ) (hp : 1 ≤ p) (hg : a (p + 2) = a (p + 1) + g) (hg2 : 2 ≤ g)
    (hk : b k = a (p + 1) + 1) :
    (∀ j, j ≤ g - 2 → b (k + j) = a (p + 1) + 1 + j) ∧
      win k (g - 2) = List.replicate (g - 2) 1 := by
  have hc := consec k (a (p + 1) + 1) (g - 2) hk (fun j hj => bv p _ hp (by omega) (by omega))
  refine ⟨hc, win_rep k 1 (g - 2) (fun j hj => ?_)⟩
  have e1 := hc j (by omega)
  have e2 := hc (j + 1) (by omega)
  have e3 := D_eqI (k + j) (k + (j + 1)) (by omega)
  omega

theorem DVs (L : ℕ) : ∀ p d k, 1 ≤ p → b k + d = a (p + 1) →
    (∀ m, b k < m → m ≤ a (p + 1) → ∀ j, b j ≠ m) →
    dv (some d) (gl (win p (L + 1))) = win k (dv (some d) (gl (win p (L + 1)))).length := by
  induction L with
  | zero => intro p d k _ _ _; rfl
  | succ L ih =>
    intro p d k hp hk hno
    rw [gl_win]
    have hg := agap p hp
    generalize 2 * D (p + 1) + 1 - D p = g at hg ⊢
    have e3 : p + 1 + 1 = p + 2 := rfl
    rcases Nat.lt_or_ge g 2 with hg2 | hg2
    · interval_cases g
      · rw [dv_zero]
        apply ih (p + 1) d k (by omega)
        · rw [e3]; omega
        · intro m hm1 hm2
          rw [e3] at hm2
          exact hno m hm1 (by omega)
      · rw [dv_one_some]
        apply ih (p + 1) (d + 1) k (by omega)
        · rw [e3]; omega
        · intro m hm1 hm2 j hj
          rw [e3] at hm2
          rcases Nat.lt_or_ge m (a (p + 1) + 1) with h | h
          · exact hno m hm1 (by omega) j hj
          · exact disj (p + 2) j (by omega)
    · rw [dv_big_some d g _ hg2]
      have hb1 : b (k + 1) = a (p + 1) + 1 :=
        nextb k _ (by omega) (bv p _ hp (by omega) (by omega)) (fun m h1 h2 => hno m h1 (by omega))
      obtain ⟨hr1, hr2⟩ := run p (k + 1) g hp hg hg2 hb1
      have hlast := hr1 (g - 2) le_rfl
      have hR := ih (p + 1) 1 (k + 1 + (g - 2)) (by omega) (by rw [e3]; omega) (by
        intro m hm1 hm2 j hj
        rw [e3] at hm2
        exact disj (p + 2) j (by omega))
      have hDk : D k = d + 1 := by
        have := D_eqI k (k + 1) rfl
        omega
      simp only [List.length_cons, List.length_append, List.length_replicate]
      rw [show g - 2 + (dv (some 1) (gl (win (p + 1) (L + 1)))).length + 1 =
        ((g - 2) + (dv (some 1) (gl (win (p + 1) (L + 1)))).length) + 1 by omega]
      show (d + 1) :: (List.replicate (g - 2) 1 ++ dv (some 1) (gl (win (p + 1) (L + 1)))) =
        D k :: win (k + 1) ((g - 2) + (dv (some 1) (gl (win (p + 1) (L + 1)))).length)
      rw [win_add (k + 1) (g - 2) _, hr2, ← hR, hDk]

theorem DVn (L : ℕ) : ∀ p, 1 ≤ p → ∃ k, p < k ∧
    dv none (gl (win p (L + 1))) = win k (dv none (gl (win p (L + 1)))).length := by
  induction L with
  | zero => intro p _; exact ⟨p + 1, by omega, rfl⟩
  | succ L ih =>
    intro p hp
    rw [gl_win]
    have hg := agap p hp
    generalize 2 * D (p + 1) + 1 - D p = g at hg ⊢
    have e3 : p + 1 + 1 = p + 2 := rfl
    rcases Nat.lt_or_ge g 2 with hg2 | hg2
    · interval_cases g
      · rw [dv_zero]
        obtain ⟨k, hk, e⟩ := ih (p + 1) (by omega)
        exact ⟨k, by omega, e⟩
      · rw [dv_one_none]
        obtain ⟨k, hk, e⟩ := ih (p + 1) (by omega)
        exact ⟨k, by omega, e⟩
    · rw [dv_big_none g _ hg2]
      obtain ⟨k0, hk0⟩ := bv p (a (p + 1) + 1) hp (by omega) (by omega)
      have hk0p : p < k0 := by
        have h1 := ab (p + 1) (by omega)
        by_contra hc
        have := bmono.monotone (show k0 ≤ p + 1 by omega)
        omega
      obtain ⟨hr1, hr2⟩ := run p k0 g hp hg hg2 hk0
      have hlast := hr1 (g - 2) le_rfl
      have hR := DVs L (p + 1) 1 (k0 + (g - 2)) (by omega) (by rw [e3]; omega) (by
        intro m hm1 hm2 j hj
        rw [e3] at hm2
        exact disj (p + 2) j (by omega))
      refine ⟨k0, hk0p, ?_⟩
      simp only [List.length_append, List.length_replicate]
      rw [win_add k0 (g - 2) _, hr2, ← hR]

theorem DC (p L : ℕ) (hp : 1 ≤ p) :
    ∃ k, p < k ∧ der (win p L) = win k (der (win p L)).length := by
  cases L with
  | zero => exact ⟨p + 1, by omega, rfl⟩
  | succ L => exact DVn L p hp

/-- The pattern P occurs at arbitrarily large positions. -/
def Occ (P : List ℕ) : Prop := ∀ N, ∃ p, N ≤ p ∧ win p P.length = P

theorem Occ_nil : Occ [] := fun N => ⟨N, le_rfl, rfl⟩

theorem Occ_der (P : List ℕ) (h : Occ P) : Occ (der P) := by
  intro N
  obtain ⟨p, hp, e⟩ := h (N + 1)
  obtain ⟨k, hk, e2⟩ := DC p P.length (by omega)
  rw [e] at e2
  exact ⟨k, by omega, e2.symm⟩

theorem Occ_infix (u v : List ℕ) (h : Occ u) (hv : v <:+: u) : Occ v := by
  obtain ⟨s, t, rfl⟩ := hv
  intro N
  obtain ⟨p, hp, e⟩ := h N
  refine ⟨p + s.length, by omega, ?_⟩
  rw [List.length_append, List.length_append, win_add p (s.length + v.length) t.length,
    win_add p s.length v.length] at e
  have h1 := (List.append_inj e (by simp [win_len])).1
  exact (List.append_inj h1 (by simp [win_len])).2

theorem Occ_ext (P : List ℕ) (h : Occ P) : Occ (P ++ [1]) ∨ Occ (P ++ [2]) ∨ Occ (P ++ [3]) := by
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  simp only [Occ, not_forall, not_exists, not_and] at h1 h2 h3
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  obtain ⟨N3, hN3⟩ := h3
  obtain ⟨p, hp, e⟩ := h (N1 + N2 + N3)
  have hw : ∀ x, D (p + P.length) = x → win p (P ++ [x]).length = P ++ [x] := by
    intro x hx
    rw [List.length_append, win_add, e, ← hx]
    rfl
  have hd1 := D_ge (p + P.length)
  have hd3 := D_le (p + P.length)
  rcases (show D (p + P.length) = 1 ∨ D (p + P.length) = 2 ∨ D (p + P.length) = 3 by omega)
    with hx | hx | hx
  · exact hN1 p (by omega) (hw 1 hx)
  · exact hN2 p (by omega) (hw 2 hx)
  · exact hN3 p (by omega) (hw 3 hx)

/-- The pair x, y occurs in one of the first j derived windows of P. -/
def reachT (x y : ℕ) : ℕ → List ℕ → Bool
  | 0, P => decide ([x,y] <:+: P)
  | j + 1, P => decide ([x,y] <:+: P) || reachT x y j (der P)

/-- Search tree over right extensions of P. -/
def good (x y J : ℕ) : ℕ → List ℕ → Bool
  | 0, P => reachT x y J P
  | f + 1, P => reachT x y J P ||
      (good x y J f (P ++ [1]) && good x y J f (P ++ [2]) && good x y J f (P ++ [3]))

theorem reach_sound (x y j : ℕ) (P : List ℕ) (hp : Occ P) (h : reachT x y j P = true) : Occ [x,y] := by
  induction j generalizing P with
  | zero => exact Occ_infix P _ hp (of_decide_eq_true h)
  | succ j ih =>
    simp only [reachT,Bool.or_eq_true,decide_eq_true_eq] at h
    exact h.elim (Occ_infix P _ hp) (ih _ (Occ_der P hp))

theorem good_sound (x y J f : ℕ) (P : List ℕ) (hp : Occ P) (h : good x y J f P = true) : Occ [x,y] := by
  induction f generalizing P with
  | zero => exact reach_sound x y J P hp h
  | succ f ih =>
    simp only [good,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨⟨u,v⟩,w⟩
    · exact reach_sound x y J P hp h
    rcases Occ_ext P hp with e|e|e
    · exact ih _ e u
    · exact ih _ e v
    · exact ih _ e w

theorem pairIO (x y J f : ℕ) (h : good x y J f [] = true) :
    ∀ N, ∃ p, N ≤ p ∧ 1 ≤ p ∧ a (p + 2) = a (p + 1) + (2 * y + 1 - x) := by
  intro N
  obtain ⟨p, hp, e⟩ := good_sound x y J f [] Occ_nil h (N + 1)
  have e' : [D p, D (p + 1)] = [x, y] := e
  simp only [List.cons.injEq] at e'
  refine ⟨p, by omega, by omega, ?_⟩
  rw [agap p (by omega), e'.1, e'.2.1]

end P297999

set_option maxHeartbeats 3000000 in
open OMA.S_oeis_a297999 in
theorem OMA.solution : type_of% @OMA.S_oeis_a297999.main := by
  refine ⟨fun k hk => ?_, fun d hd => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    refine ⟨?_, P297999.agap_le6 k⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · show a 0 ≤ a 1
      rw [P297999.a0, P297999.a1]
      norm_num
    · exact P297999.astep k hk1
  · have key : ∀ N, ∃ p, N ≤ p ∧ 1 ≤ p ∧ a (p + 2) = a (p + 1) + d := by
      simp only [Finset.mem_range] at hd
      interval_cases d
      · exact P297999.pairIO 3 1 7 8 (by decide +kernel)
      · exact P297999.pairIO 2 1 2 6 (by decide +kernel)
      · exact P297999.pairIO 1 1 2 5 (by decide +kernel)
      · exact P297999.pairIO 2 2 4 7 (by decide +kernel)
      · exact P297999.pairIO 1 2 3 7 (by decide +kernel)
      · exact P297999.pairIO 2 3 7 9 (by decide +kernel)
      · exact P297999.pairIO 1 3 3 8 (by decide +kernel)
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨p, hp, -, e⟩ := key N
    refine ⟨p + 2, ?_, by omega⟩
    simp only [Set.mem_setOf_eq]
    exact ⟨by omega, by simpa using e⟩

import OMAStatements.S_oeis_a273828

section Proof_a273828
open OMA.S_oeis_a273828

-- 1. Equivalence between finite-box stageCfg and infinite-plane J
def K (r : ℕ) (g : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  applyRule r (g x y) (g x (y - 1)) (g x (y + 1)) (g (x - 1) y) (g (x + 1) y)

def J (r : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t + 1, x, y => K r (J r t) x y

def Z (g : ℤ → ℤ → Bool) (t : ℕ) : List (List Bool) :=
  (List.range (2 * t + 1)).map fun (iy : ℕ) =>
    (List.range (2 * t + 1)).map fun (ix : ℕ) =>
      g ((ix : ℤ) - ↑t) ((iy : ℤ) - ↑t)

lemma q7 {α : Type} (n : ℕ) (f : ℕ → α) (i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD, hi]

lemma q18 {α β γ : Type} (xs : List α) (c : α → β) (f : β → γ) :
    List.map f (List.flatMap (fun a => [c a]) xs) = List.map (fun a => f (c a)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

lemma q19 (z : ℤ) : |z| - 1 ≤ |z - 1| ∧ |z| - 1 ≤ |z + 1| := by
  cases abs_cases z <;> cases abs_cases (z - 1) <;> cases abs_cases (z + 1) <;> omega

lemma q21 (r : ℕ) (hr0 : applyRule r false false false false false = false) (t : ℕ) :
    ∀ x y : ℤ, (t : ℤ) < |x| + |y| → J r t x y = false := by
  induction t with
  | zero =>
    intro x y h
    have hne : ¬(x = 0 ∧ y = 0) := by rintro ⟨rfl, rfl⟩; simp at h
    simp [J, hne]
  | succ t ih =>
    intro x y h
    change K r (J r t) x y = false
    unfold K
    have hx := q19 x
    have hy := q19 y
    simp (disch:=omega) only [ih]
    exact hr0

lemma X (t : ℕ) (g : ℤ → ℤ → Bool)
    (hg : ∀ x y : ℤ, (t : ℤ) < |x| + |y| → g x y = false) (x y : ℤ) :
    getCell t (false, Z g t) x y = g x y := by
  unfold getCell
  split_ifs with h
  · rcases h with ⟨hx1, hx2, hy1, hy2⟩
    have hiy : (y + ↑t).toNat < 2 * t + 1 := by omega
    have hix : (x + ↑t).toNat < 2 * t + 1 := by omega
    have hiy_eq : (((y + ↑t).toNat : ℤ) - ↑t) = y := by omega
    have hix_eq : (((x + ↑t).toNat : ℤ) - ↑t) = x := by omega
    unfold Z
    rw [q7 _ _ _ _ hiy, q7 _ _ _ _ hix, hix_eq, hiy_eq]
  · symm
    apply hg
    cases abs_cases x <;> cases abs_cases y <;> omega

lemma F (r : ℕ) (hr0 : applyRule r false false false false false = false) (t : ℕ) :
    stageCfg r t = (false, Z (J r t) t) := by
  induction t with
  | zero => simp [stageCfg, Z, J]
  | succ t ih =>
    rw [stageCfg, ih]
    have hg : getCell t (false, Z (J r t) t) = J r t := by
      funext x y
      exact X t (J r t) (q21 r hr0 t) x y
    dsimp only [stepCfg]
    rw [hg, hr0]
    simp only [List.bind_eq_flatMap, List.pure_def, q18, Z, J, K]

-- 2. Closed-form characterization j for both Rule 950 and Rule 1014
def A (t a b : ℕ) : Bool :=
  if t = 0 then decide (a = 0 ∧ b = 0)
  else if t < a + b then false
  else if a + b = t then true
  else if a + b = t - 1 then decide (Nat.choose (t + 1) (a + 1) % 2 = 0)
  else decide ¬(t % 4 = 3 ∧ 7 ≤ t ∧ a + b = t - 3 ∧ (a = 0 ∨ b = 0))

def j (t : ℕ) (x y : ℤ) : Bool :=
  A t x.natAbs y.natAbs

lemma U (t : ℕ) (x y : ℤ) (h : (t : ℤ) < |x| + |y|) :
    j t x y = false := by
  unfold j A
  have hlt : t < x.natAbs + y.natAbs := by
    cases abs_cases x <;> cases abs_cases y <;> omega
  split_ifs with h0
  · subst h0
    have hne : ¬(x.natAbs = 0 ∧ y.natAbs = 0) := by omega
    exact decide_eq_false hne
  · rfl

lemma q22 (r : ℕ) (hr : r = 950 ∨ r = 1014) (t : ℕ) (ht : t < 7) :
    stageCfg r t = (false, Z (j t) t) := by
  rcases hr with rfl | rfl <;> interval_cases t <;> decide +kernel

lemma q17 (r : ℕ) (hr : r = 950 ∨ r = 1014) (t : ℕ) (ht : t < 7) (x y : ℤ) :
    J r t x y = j t x y := by
  have hr0 : applyRule r false false false false false = false := by
    rcases hr with rfl | rfl <;> decide
  have h1 := X t (J r t) (q21 r hr0 t) x y
  have h2 := X t (j t) (U t) x y
  rw [← h1, ← h2, ← F r hr0 t, q22 r hr t ht]

-- 3. Symmetries and rule-bit lemmas
lemma q24 (t a b : ℕ) : A t b a = A t a b := by
  unfold A
  have hab : b + a = a + b := Nat.add_comm b a
  rw [hab]
  split_ifs with h0 h1 h2 h3
  · simp [and_comm]
  · rfl
  · rfl
  · have hsymm : b + 1 = (t + 1) - (a + 1) := by omega
    have hle : a + 1 ≤ t + 1 := by omega
    rw [hsymm, Nat.choose_symm hle]
  · simp [or_comm]

lemma p (t : ℕ) (x y : ℤ) : j t (-x) y = j t x y := by
  simp [j]

lemma D (t : ℕ) (x y : ℤ) : j t x (-y) = j t x y := by
  simp [j]

lemma H (t : ℕ) (x y : ℤ) : j t y x = j t x y := by
  exact q24 t x.natAbs y.natAbs

lemma q2 (r : ℕ) (c n1 s1 w1 e1 n2 s2 w2 e2 : Bool)
    (h : n1.toNat + s1.toNat + w1.toNat + e1.toNat = n2.toNat + s2.toNat + w2.toNat + e2.toNat) :
    applyRule r c n1 s1 w1 e1 = applyRule r c n2 s2 w2 e2 := by
  simp only [applyRule, h]

lemma q8 (r t : ℕ) (x y : ℤ) :
    K r (j t) (-x) y = K r (j t) x y := by
  unfold K
  have h1 : -x - 1 = -(x + 1) := by omega
  have h2 : -x + 1 = -(x - 1) := by omega
  rw [h1, h2, p, p t x (y - 1), p t x (y + 1),
      p t (x + 1) y, p t (x - 1) y]
  apply q2; omega

lemma q9 (r t : ℕ) (x y : ℤ) :
    K r (j t) x (-y) = K r (j t) x y := by
  unfold K
  have h1 : -y - 1 = -(y + 1) := by omega
  have h2 : -y + 1 = -(y - 1) := by omega
  rw [h1, h2, D, D t x (y + 1), D t x (y - 1),
      D t (x - 1) y, D t (x + 1) y]
  apply q2; omega

lemma q13 (r t : ℕ) (x y : ℤ) :
    K r (j t) y x = K r (j t) x y := by
  unfold K
  rw [H t y x, H t y (x - 1), H t y (x + 1),
      H t (y - 1) x, H t (y + 1) x]
  apply q2; omega

lemma P (r : ℕ) (hr : r = 950 ∨ r = 1014) :
    applyRule r false false false false false = false := by
  rcases hr with rfl | rfl <;> decide

lemma q1 (r : ℕ) (hr : r = 950 ∨ r = 1014) (n s w e : Bool)
    (h : n.toNat + s.toNat + w.toNat + e.toNat = 1 ∨
         n.toNat + s.toNat + w.toNat + e.toNat = 2 ∨
         n.toNat + s.toNat + w.toNat + e.toNat = 4) :
    applyRule r false n s w e = true := by
  rcases hr with rfl | rfl <;> cases n <;> cases s <;> cases w <;> cases e <;>
    simp_all [applyRule] <;> decide

lemma Q (r : ℕ) (hr : r = 950 ∨ r = 1014) (n s w e : Bool) :
    applyRule r true n s w e = decide (n.toNat + s.toNat + w.toNat + e.toNat ≠ 1) := by
  rcases hr with rfl | rfl <;> cases n <;> cases s <;> cases w <;> cases e <;> decide

lemma q3 (r : ℕ) (hr : r = 950 ∨ r = 1014) (c : Bool) :
    applyRule r c true true true true = true := by
  rcases hr with rfl | rfl <;> cases c <;> decide

-- 4. Branch helpers for A (t >= 1) and binomial parities
lemma G {t u v : ℕ} (ht : 1 ≤ t) (h : t < u + v) : A t u v = false := by
  unfold A; split_ifs <;> first | rfl | omega

lemma I {t u v : ℕ} (ht : 1 ≤ t) (h : u + v = t) : A t u v = true := by
  unfold A; split_ifs <;> first | rfl | omega

lemma E {t u v : ℕ} (ht : 1 ≤ t) (h : u + v = t - 1) :
    A t u v = decide (Nat.choose (t + 1) (u + 1) % 2 = 0) := by
  unfold A; split_ifs <;> first | rfl | omega

lemma q0 {t u v : ℕ} (ht : 2 ≤ t) (h : u + v ≤ t - 2) :
    A t u v = decide ¬(t % 4 = 3 ∧ 7 ≤ t ∧ u + v = t - 3 ∧ (u = 0 ∨ v = 0)) := by
  unfold A; split_ifs <;> first | rfl | omega

lemma l {t u v : ℕ} (ht : 2 ≤ t) (h : u + v ≤ t - 2)
    (hno : ¬(t % 4 = 3 ∧ 7 ≤ t ∧ u + v = t - 3 ∧ (u = 0 ∨ v = 0))) :
    A t u v = true := by
  rw [q0 ht h]
  exact decide_eq_true hno

lemma parity (t : ℕ) : Nat.choose (t+1) 2 % 2 = (t+1)/2%2 := by
  rw [Nat.choose_two_right,Nat.add_sub_cancel]
  have h := Nat.mul_mod (t+1) t 4
  rw [Nat.add_mod] at h
  have e : t%4 < 4 := Nat.mod_lt _ (by decide)
  generalize a : t%4=k at h e
  interval_cases k <;> norm_num at h <;> omega

lemma S (t : ℕ) (ht : t % 4 = 3) :
    Nat.choose (t + 1) 2 % 2 = 0 := by
  rw [parity]; omega

lemma q4 (t : ℕ) :
    (Nat.choose (t + 1) 2 % 2 = 1 ∧ (t + 1) % 2 = 1) ↔ t % 4 = 2 := by
  rw [parity]; omega

lemma dv (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

set_option maxHeartbeats 3200000 in
-- 5. Main inductive step on 0 <= a <= b for t >= 6
lemma q6 (r : ℕ) (hr : r = 950 ∨ r = 1014) (t : ℕ) (ht : 6 ≤ t)
    (a b : ℕ) (hab : a ≤ b) :
    K r (j t) (a : ℤ) (b : ℤ) = j (t + 1) (a : ℤ) (b : ℤ) := by
  rcases (by omega : t + 2 ≤ a + b ∨ a + b = t + 1 ∨ a + b = t ∨ a + b = t - 1 ∨
      a + b = t - 2 ∨ a + b = t - 3 ∨ a + b ≤ t - 4) with
      hL | hL | hL | hL | hL | hL | hL
  · simp (disch := omega) only [K,j,G,P r hr]
  · rcases Nat.eq_zero_or_pos a with rfl | ha <;>
      simp (disch := omega) only [K,j,G,I] <;> apply q1 r hr <;> simp
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp (disch := omega) only [K,j,G,I,E,Q r hr,Int.natAbs_natCast,Nat.choose_one_right,
        Nat.zero_add,Bool.toNat_false,dv,decide_eq_decide]
      split_ifs <;> omega
    · have u : ((a:ℤ)-1).natAbs + 1 = a := by omega
      simp (disch := omega) only [K,j,G,I,E,Q r hr,Int.natAbs_natCast,u,
        Bool.toNat_false,dv,decide_eq_decide]
      rw [Nat.choose_succ_succ (t+1) a,Nat.succ_eq_add_one]
      split_ifs <;> omega
  · rcases Nat.eq_zero_or_pos a with rfl | ha <;>
      simp (disch := omega) only [K,j,I,l,q3 r hr]
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp (disch := omega) only [K,j,l,Q r hr,E]
      simp (disch := omega) only [q0,show ((0:ℕ):ℤ).natAbs = 0 from rfl,
        show (((0:ℕ):ℤ)-1).natAbs = 1 from rfl,show (((0:ℕ):ℤ)+1).natAbs = 1 from rfl,
        Nat.zero_add,Nat.choose_one_right,show 1+1 = 2 from rfl,dv,decide_eq_decide]
      have h := q4 t
      by_cases hh : t%4 = 3
      · have := S t hh
        split_ifs <;> omega
      · by_cases y : t%4=2
        · have u := h.mpr y
          simp [u.1,u.2,hh,show (t+1)%4=3 by omega,show 7≤t+1 by omega,show b=t+1-3 by omega]
        · have := mt h.mp y
          split_ifs <;> omega
    · by_cases e : a=1 ∧ t%4=3
      · obtain ⟨rfl,w⟩ := e
        simp (disch := omega) only [K,j,l,E,Q r hr,Int.natAbs_natCast,show 1+1=2 from rfl,S t w,
          decide_true,Bool.toNat_true,decide_eq_true_eq]
        omega
      · simp (disch := omega) only [K,j,l,Q r hr,Bool.toNat_true,decide_eq_true_eq]
        omega
  · simp (disch := omega) only [K,j,l,q3 r hr]
  · rcases Nat.eq_zero_or_pos a with rfl | ha <;>
      simp (disch := omega) only [K,j,l,Q r hr,Bool.toNat_true,decide_eq_true_eq] <;> omega

lemma q5 (r : ℕ) (hr : r = 950 ∨ r = 1014) (t : ℕ) (ht : 6 ≤ t) (a b : ℕ) :
    K r (j t) (a : ℤ) (b : ℤ) = j (t + 1) (a : ℤ) (b : ℤ) := by
  by_cases hab : a ≤ b
  · exact q6 r hr t ht a b hab
  · rw [q13, H]
    exact q6 r hr t ht b a (by omega)

lemma V (r : ℕ) (hr : r = 950 ∨ r = 1014) (t : ℕ) (ht : 6 ≤ t)
    (x : ℤ) (b : ℕ) :
    K r (j t) x (b : ℤ) = j (t + 1) x (b : ℤ) := by
  by_cases hx : 0 ≤ x
  · have hx_eq : x = (x.toNat : ℤ) := by omega
    rw [hx_eq]
    exact q5 r hr t ht x.toNat b
  · have hx_eq : x = -((-x).toNat : ℤ) := by omega
    rw [hx_eq, q8, p]
    exact q5 r hr t ht (-x).toNat b

lemma q15 (r : ℕ) (hr : r = 950 ∨ r = 1014) (t : ℕ) (ht : 6 ≤ t) (x y : ℤ) :
    K r (j t) x y = j (t + 1) x y := by
  by_cases hy : 0 ≤ y
  · have hy_eq : y = (y.toNat : ℤ) := by omega
    rw [hy_eq]
    exact V r hr t ht x y.toNat
  · have hy_eq : y = -((-y).toNat : ℤ) := by omega
    rw [hy_eq, q9, D]
    exact V r hr t ht x (-y).toNat

lemma T (r : ℕ) (hr : r = 950 ∨ r = 1014) (t : ℕ) :
    ∀ x y : ℤ, J r t x y = j t x y := by
  induction t with
  | zero => exact q17 r hr 0 (by decide)
  | succ t ih =>
    by_cases ht : t < 6
    · exact q17 r hr (t + 1) (by omega)
    · intro x y
      change K r (J r t) x y = j (t + 1) x y
      have hfun : J r t = j t := funext fun u => funext fun v => ih u v
      rw [hfun]
      exact q15 r hr t (by omega) x y

lemma q10 (t : ℕ) : stageCfg 1014 t = stageCfg 950 t := by
  rw [F 1014 (P 1014 (Or.inr rfl)) t,
      F 950 (P 950 (Or.inl rfl)) t]
  have h : J 1014 t = J 950 t := by
    funext x y
    rw [T 1014 (Or.inr rfl) t x y, T 950 (Or.inl rfl) t x y]
  rw [h]

-- 6. Counting ON cells at t = 2 ^ n - 1 for 2 < n
lemma Y (n : ℕ) (hn : 2 < n) : 8 ≤ 2 ^ n := by
  exact Nat.pow_le_pow_right (by decide : 0 < 2) hn

lemma O (n : ℕ) (hn : 2 < n) (x y : ℤ) :
    j (2 ^ n - 1) x y =
      decide (x.natAbs + y.natAbs ≤ 2 ^ n - 1 ∧
        ¬(x.natAbs + y.natAbs = 2 ^ n - 4 ∧ (x.natAbs = 0 ∨ y.natAbs = 0))) := by
  have hpow8 : 8 ≤ 2 ^ n := Y n hn
  have ht7 : 7 ≤ 2 ^ n - 1 := by omega
  have ht1 : 2 ^ n - 1 + 1 = 2 ^ n := by omega
  have hmod4 : (2 ^ n - 1) % 4 = 3 := by
    have hdiv : 4 ∣ 2 ^ n := by
      have hn2 : 2 ≤ n := by omega
      rcases Nat.exists_eq_add_of_le hn2 with ⟨k, rfl⟩
      rw [Nat.pow_add]
      exact ⟨2 ^ k, rfl⟩
    rcases hdiv with ⟨m, hm⟩
    omega
  unfold j A
  split_ifs with h0 hgt heq htm1
  · omega
  · have hfalse : ¬(x.natAbs + y.natAbs ≤ 2 ^ n - 1) := by omega
    simp [hfalse]
  · have hle : x.natAbs + y.natAbs ≤ 2 ^ n - 1 := by omega
    have hne : x.natAbs + y.natAbs ≠ 2 ^ n - 4 := by omega
    simp [hle, hne]
  · have hle : x.natAbs + y.natAbs ≤ 2 ^ n - 1 := by omega
    have hne : x.natAbs + y.natAbs ≠ 2 ^ n - 4 := by omega
    rw [ht1]
    have hdvd : 2 ∣ (2 ^ n).choose (x.natAbs + 1) :=
      Nat.Prime.dvd_choose_pow Nat.prime_two (Nat.succ_ne_zero _) (by omega)
    rcases hdvd with ⟨m, hm⟩
    have hmod2 : (2 ^ n).choose (x.natAbs + 1) % 2 = 0 := by omega
    simp [hmod2, hle, hne]
  · have hle : x.natAbs + y.natAbs ≤ 2 ^ n - 1 := by omega
    have hsub : 2 ^ n - 1 - 3 = 2 ^ n - 4 := by omega
    simp [hmod4, ht7, hle, hsub]

lemma q23 (N L R : ℕ) (hLR : L ≤ R) :
    ((List.range N).map fun (i : ℕ) => decide (L ≤ i ∧ i < R)).count true =
      if N ≤ L then 0 else if N ≤ R then N - L else R - L := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih]
    simp only [List.map_cons, List.map_nil, List.count_nil, List.count_cons,
      beq_true, decide_eq_true_eq]
    split_ifs <;> omega

lemma q11 (N L R h1 : ℕ) (hL1 : L ≤ h1) (h1R : h1 < R) :
    ((List.range N).map fun (i : ℕ) => decide (L ≤ i ∧ i < R ∧ i ≠ h1)).count true =
      if N ≤ L then 0 else if N ≤ h1 then N - L else if N ≤ R then N - (L + 1) else R - (L + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih]
    simp only [List.map_cons, List.map_nil, List.count_nil, List.count_cons,
      beq_true, decide_eq_true_eq]
    split_ifs <;> omega

lemma q20 (N h1 h2 : ℕ) (hh : h1 < h2) :
    ((List.range N).map fun (i : ℕ) => decide (i ≠ h1 ∧ i ≠ h2)).count true =
      if N ≤ h1 then N else if N ≤ h2 then N - 1 else N - 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih]
    simp only [List.map_cons, List.map_nil, List.count_nil, List.count_cons,
      beq_true, decide_eq_true_eq]
    split_ifs <;> omega

def C (t iy : ℕ) : ℕ :=
  if iy = t then 2 * t - 1
  else if iy = 3 ∨ iy = 2 * t - 3 then 6
  else if iy < t then 2 * iy + 1
  else 2 * (2 * t - iy) + 1

lemma q25 (n t : ℕ) (hn : 2 < n) (ht_def : t = 2 ^ n - 1)
    (iy : ℕ) (hiy : iy < 2 * t + 1) :
    (((List.range (2 * t + 1)).map fun (ix : ℕ) =>
      j t ((ix : ℤ) - ↑t) ((iy : ℤ) - ↑t)).count true) =
      C t iy := by
  have hpow8 : 8 ≤ 2 ^ n := Y n hn
  have ht7 : 7 ≤ t := by omega
  let ay := ((iy:ℤ) - ↑t).natAbs
  have e : ay ≤ t := by unfold ay; omega
  rcases (by omega : iy=t ∨ (iy=3 ∨ iy=2*t-3) ∨ (iy≠t ∧ iy≠3 ∧ iy≠2*t-3)) with h|h|h
  all_goals first
    | guard_hyp h : iy = t; refine Eq.trans (congrArg (List.count true) ?_) ((q20 (2*t+1) 3 (2*t-3) (by omega)).trans ?_)
    | guard_hyp h : iy = 3 ∨ iy = 2*t-3; refine Eq.trans (congrArg (List.count true) ?_) ((q11 (2*t+1) (t-3) (t+4) t (by omega) (by omega)).trans ?_)
    | refine Eq.trans (congrArg (List.count true) ?_) ((q23 (2*t+1) ay (2*t+1-ay) (by omega)).trans ?_)
  all_goals first
    | apply List.map_congr_left; intro ix hx; rw [List.mem_range] at hx
      rw [ht_def,O n hn,decide_eq_decide]; omega
    | unfold C; split_ifs <;> omega

def W (t N : ℕ) : ℤ :=
  if N ≤ t + 1 then
    (N : ℤ) ^ 2 - (if 3 < N then 1 else 0) - (if t < N then 2 else 0)
  else
    ((t : ℤ) + 1) ^ 2 + 2 * (t : ℤ) * ((N : ℤ) - (t : ℤ) - 1) -
      ((N : ℤ) - (t : ℤ) - 1) ^ 2 - 3 - (if 2 * t - 3 < N then 1 else 0)

lemma q12 (t : ℕ) (ht : 7 ≤ t) (N : ℕ) (hN : N ≤ 2 * t + 1) :
    (((List.range N).map (C t)).sum : ℤ) = W t N := by
  induction N with
  | zero => simp [W]
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Nat.cast_add, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    unfold W C
    push_cast
    by_cases hNt : N = t
    · rw [hNt]
      have hcast : ((2 * t - 1 : ℕ) : ℤ) = 2 * (t : ℤ) - 1 := by omega
      split_ifs <;> try omega
      all_goals (rw [hcast]; ring)
    · by_cases hN3 : N = 3
      · rw [hN3]
        split_ifs <;> omega
      · by_cases hN2t3 : N = 2 * t - 3
        · have hcastN : (N : ℤ) = 2 * (t : ℤ) - 3 := by omega
          split_ifs <;> try omega
          all_goals (rw [hcastN]; ring)
        · by_cases hlt : N < t
          · split_ifs <;> try omega
            all_goals ring
          · by_cases hNt1 : N = t + 1
            · have hcast1 : ((2 * t - N : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
              split_ifs <;> try omega
              all_goals (rw [hcast1, hNt1]; push_cast; ring)
            · have hgt : t + 1 < N := by omega
              have hcast2 : ((2 * t - N : ℕ) : ℤ) = 2 * (t : ℤ) - (N : ℤ) := by omega
              split_ifs <;> try omega
              all_goals (rw [hcast2]; ring)

theorem OMA.solution : type_of% @OMA.S_oeis_a273828.main := by
  constructor
  · intro n
    unfold a countOn
    rw [q10]
  · intro n hn
    unfold a countOn
    rw [F 950 (P 950 (Or.inl rfl)) (2 ^ n - 1)]
    unfold Z
    rw [List.map_map]
    have hpow8 : 8 ≤ 2 ^ n := Y n hn
    set t := 2 ^ n - 1 with ht_def
    have ht7 : 7 ≤ t := by omega
    have hrows : List.map ((fun (row : List Bool) => List.count true row) ∘ fun (iy : ℕ) =>
        List.map (fun (ix : ℕ) => J 950 t ((ix : ℤ) - ↑t) ((iy : ℤ) - ↑t))
          (List.range (2 * t + 1))) (List.range (2 * t + 1)) =
        List.map (C t) (List.range (2 * t + 1)) := by
      apply List.map_congr_left
      intro iy hiy
      rw [List.mem_range] at hiy
      simp only [Function.comp_apply]
      simp only [T 950 (Or.inl rfl)]
      exact q25 n t hn ht_def iy hiy
    rw [hrows, q12 t ht7 (2 * t + 1) (le_refl _)]
    unfold W
    have hnot : ¬(2 * t + 1 ≤ t + 1) := by omega
    have hlt3 : 2 * t - 3 < 2 * t + 1 := by omega
    simp only [hnot, hlt3, ↓reduceIte]
    push_cast
    have hpow4 : (4 : ℤ) ^ n = ((2 : ℤ) ^ n) ^ 2 := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    have ht_int : (t : ℤ) = (2 : ℤ) ^ n - 1 := by
      rw [ht_def, Nat.cast_sub (by omega), Nat.cast_pow]; simp
    rw [ht_int, hpow4]
    ring

end Proof_a273828

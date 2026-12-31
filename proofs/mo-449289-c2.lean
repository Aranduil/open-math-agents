import OMAStatements.S_mo_449289_c2
-- Credit: @yhay81 (original proof and statement).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7b2b5dc0514d80250b2dee30824beea6cf1c5a3/proofs/mo-449289-c2.lean
-- Shorter family construction and growth dichotomy: @zhaohaix, with Codex.
-- Reused arithmetic, inverse-index, coercion, and uniqueness lemmas from the source.
namespace CommutingGrowth
open OMA.S_mo_449289_c2

def F (x : ℕ) : ℕ := (x ^ 2 + x + 4) / 2

lemma F_two (x : ℕ) : 2 * F x = x ^ 2 + x + 4 := by
  have h : 2 ∣ x ^ 2 + x + 4 := by
    have := Nat.even_mul_succ_self x
    obtain ⟨r, hr⟩ := this
    exact ⟨r + 2, by nlinarith⟩
  unfold F
  omega

lemma F_add (x d : ℕ) : F x + d * (x + 1) ≤ F (x + d) := by
  have h1 := F_two x
  have h2 := F_two (x + d)
  have : d ≤ d ^ 2 := Nat.le_self_pow (by norm_num) d
  nlinarith

lemma F_succ (x : ℕ) : F (x + 1) = F x + x + 1 := by
  have h1 := F_two x
  have h2 := F_two (x + 1)
  nlinarith

lemma F_mono : StrictMono F := strictMono_nat_of_lt_succ (fun n => by rw [F_succ]; omega)

lemma F_gt (x : ℕ) : x + 1 < F x := by
  induction x with
  | zero => decide
  | succ n ih => rw [F_succ]; rcases n with _ | n
                 · decide
                 · omega

lemma F_ge (x : ℕ) (hx : 3 ≤ x) : x + 5 ≤ F x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx
  have := F_add 3 d
  have h3 : F 3 = 8 := by decide
  omega

/-- If `a + d ≤ b` then `F a + d ≤ F b`, with room `a`. -/
lemma F_le (a b d : ℕ) (h : a + d ≤ b) : F a + d * (a + 1) ≤ F b :=
  (F_add a d).trans (F_mono.monotone h)

def idx (k : ℕ) : ℕ := Nat.findGreatest (fun n => F n ≤ k) k

lemma idx_lt (k : ℕ) (hk : 0 < k) : idx k < k := by
  by_contra h
  have h0 : idx k ≠ 0 := by omega
  have : F (idx k) ≤ k := Nat.findGreatest_of_ne_zero (P := fun n => F n ≤ k) (n := k) (m := idx k) rfl h0
  have h2 := F_gt (idx k)
  omega

lemma idx_eq (n k : ℕ) (h1 : F n ≤ k) (h2 : k < F (n + 1)) : idx k = n := by
  have hg := F_gt n
  apply le_antisymm
  · by_contra h
    have h0 : idx k ≠ 0 := by omega
    have : F (idx k) ≤ k := Nat.findGreatest_of_ne_zero (P := fun n => F n ≤ k) (n := k) (m := idx k) rfl h0
    have h3 := F_mono.monotone (show n + 1 ≤ idx k by omega)
    omega
  · exact Nat.le_findGreatest (by omega) h1

lemma idx_spec (k : ℕ) (hk : 2 ≤ k) : F (idx k) ≤ k ∧ k < F (idx k + 1) := by
  constructor
  · exact Nat.findGreatest_spec (P := fun n => F n ≤ k) (m := 0) (Nat.zero_le _)
      (by simpa using (show F 0 ≤ k from hk))
  · by_contra h
    have h2 := F_gt (idx k + 1)
    have := Nat.le_findGreatest (P := fun n => F n ≤ k) (n := k) (m := idx k + 1) (by omega)
      (by omega)
    change idx k + 1 ≤ idx k at this
    omega

abbrev Bits := ℕ → Bool

def bit (b : Bits) (k : ℕ) : ℕ := (b k).toNat

lemma bit_bound (b : Bits) (k : ℕ) : bit b k ≤ 1 := by
  unfold bit
  cases b k <;> decide

/-- A valid initial segment, with disjoint value ranges at consecutive positions. -/
structure Seed (N : ℕ) (A : ℕ → Bits → ℕ) : Prop where
  bounds : ∀ k, 1 ≤ k → k ≤ F N → ∀ b, F k + 2 ≤ A k b ∧
    A k b ≤ A k (fun _ => true) ∧ A k b + 2 ≤ F (F k)
  inc : ∀ k, 1 ≤ k → k + 1 ≤ F N → ∀ b c, A k b < A (k+1) c
  anchors : ∀ n, 1 ≤ n → n ≤ N → ∀ b, A (F n) b = F (A n b)

variable {N : ℕ} {A : ℕ → Bits → ℕ}

/-- The upper envelope of the previous anchor leaves two slots at every free site. -/
def build (N : ℕ) (A : ℕ → Bits → ℕ) (k : ℕ) : Bits → ℕ :=
  if _h : k ≤ F N then A k
  else if F (idx k) = k then fun b => F (build N A (idx k) b)
  else fun b => max (F k + 2) (F (build N A (idx k) (fun _ => true)) +
                    2 * (k - F (idx k)) - 1) + bit b k
termination_by k
decreasing_by all_goals exact idx_lt k (by omega)

lemma initial {k : ℕ} (hk : k ≤ F N) : build N A k = A k := by
  rw [build, dif_pos hk]

lemma anchor (H : Seed N A) (b : Bits) {n : ℕ} (hn : 1 ≤ n) :
    build N A (F n) b = F (build N A n b) := by
  by_cases h : n ≤ N
  · have t := F_mono.monotone h
    have := F_gt n
    rw [initial t, initial (by omega : n ≤ F N), H.anchors n hn h]
  · have t := F_mono (show N < n by omega)
    rw [build, dif_neg (by omega), idx_eq n _ le_rfl (F_mono (Nat.lt_succ_self n)), if_pos rfl]

lemma inside (A : ℕ → Bits → ℕ) (b : Bits) {n i : ℕ}
    (hn : N ≤ n) (hi : 1 ≤ i) (hin : i ≤ n) :
    build N A (F n + i) b =
      max (F (F n + i) + 2) (F (build N A n (fun _ => true)) + 2*i - 1) + bit b (F n+i) := by
  have := F_mono.monotone hn
  rw [build, dif_neg (by omega), idx_eq n _ (by omega) (by rw [F_succ]; omega),
      if_neg (by omega), Nat.add_sub_cancel_left]

theorem bounds (H : Seed N A) (k : ℕ) (hk : 1 ≤ k) (b : Bits) :
    F k + 2 ≤ build N A k b ∧ build N A k b ≤ build N A k (fun _ => true) ∧
    build N A k b + 2 ≤ F (F k) := by
  induction k using Nat.strong_induction_on generalizing b with
  | _ k ih =>
  by_cases h : k ≤ F N
  · rw [initial h]; exact H.bounds k hk h b
  have two : 2 ≤ F N := F_mono.monotone (Nat.zero_le N)
  obtain ⟨a, c⟩ := idx_spec k (by omega)
  have t := idx_lt k hk
  generalize idx k = n at a c t
  have hN : N ≤ n := by
    by_contra! w
    have := F_mono.monotone (show n+1 ≤ N by omega)
    omega
  have hn : 1 ≤ n := by
    by_contra! w
    have := F_mono.monotone (show n+1 ≤ 1 by omega)
    have : F 1 = 3 := rfl
    omega
  obtain ⟨lo, mid, up⟩ := ih n t hn b
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le a
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [add_zero, anchor H b hn, anchor H _ hn]
    have := F_le _ _ 2 lo
    have := F_le _ _ 2 up
    exact ⟨by omega, F_mono.monotone mid, by omega⟩
  rw [F_succ] at c
  have u := (ih n t hn (fun _ => true)).2.2

  have w := F_le (F n) (F n+i) i le_rfl
  have w' : 2*i ≤ i*(F n+1) := by
    rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left i (by have := F_gt n; omega)
  have m := F_le (build N A n (fun _ => true)) (F (F n+i)) (2*i+2) (by omega)
  have v : 2*i+2 ≤ (2*i+2)*(build N A n (fun _ => true)+1) := Nat.le_mul_of_pos_right _ (by omega)
  have g := F_ge (F (F n+i)) (by have := F_gt (F n+i); omega)
  have b1 := bit_bound b (F n+i)
  rw [inside A b hN hi (by omega), inside A _ hN hi (by omega)]
  have : bit (fun _ => true) (F n+i) = 1 := rfl
  rcases le_total (F (F n+i)+2) (F (build N A n (fun _ => true))+2*i-1) with hle|hle
  · rw [max_eq_right hle]; omega
  · rw [max_eq_left hle]; omega

lemma separated (H : Seed N A) (k : ℕ) (hk : 1 ≤ k) (b c : Bits) :
    build N A k b < build N A (k+1) c := by
  induction k using Nat.strong_induction_on generalizing b c with
  | _ k ih =>
  by_cases h : k+1 ≤ F N
  · rw [initial h, initial (by omega : k ≤ F N)]
    exact H.inc k hk h b c
  have two : 2 ≤ F N := F_mono.monotone (Nat.zero_le N)
  obtain ⟨a, e⟩ := idx_spec k (by omega)
  have t := idx_lt k hk
  generalize idx k = n at a e t
  have hn : N ≤ n := by
    by_contra! w
    have := F_mono.monotone (show n+1 ≤ N by omega)
    omega
  by_cases z : n = 0
  · subst n
    have : k = 2 := by change 2 ≤ k at a; change k < 3 at e; omega
    subst k
    have hh := (bounds H 2 (by decide) b).2.2
    have hl := (bounds H 1 le_rfl c).1
    change _ + 2 ≤ 17 at hh
    change 5 ≤ _ at hl
    change _ < build N A (F 1) c
    rw [anchor H c le_rfl]
    exact lt_of_lt_of_le (show build N A 2 b < 17 by omega) (F_mono.monotone hl)
  have hp : 1 ≤ n := by omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le a
  rw [F_succ] at e
  have bb := bit_bound b (F n+i)
  have B := bounds H n hp b
  have T := bounds H n hp (fun _ => true)
  have add := F_succ (F n+i)
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [add_zero, anchor H b hp, inside A c hn le_rfl hp]
    have := F_mono.monotone B.2.1
    omega
  rw [inside A b hn hi (by omega)]
  by_cases last : i = n
  · subst i
    rw [← F_succ n, anchor H c (by omega)]
    have hnext := (bounds H (n+1) (by omega) c).1
    have hl := F_le _ _ 2 hnext
    rw [F_succ n] at hl
    have room := F_le _ _ 1 (ih n t hp (fun _ => true) c)
    have gap : 2*n ≤ F n+2 := by
      have := F_le 1 n (n-1) (by omega)
      have : F 1 = 3 := rfl
      omega
    omega
  · rw [Nat.add_assoc (F n) i 1, inside A c hn (by omega) (by omega)]
    rw [← Nat.add_assoc (F n) i 1]
    have := F_gt n
    omega


lemma f_coe (n : ℕ+) : ((f n : ℕ+) : ℕ) = F n := rfl

def toP (u : ℕ → ℕ) (n : ℕ+) : ℕ+ := (u n).toPNat'

lemma toP_coe (u : ℕ → ℕ) (hu : ∀ k, 1 ≤ k → F k + 2 ≤ u k) (n : ℕ+) :
    ((toP u n : ℕ+) : ℕ) = u n := by
  have := hu n n.pos
  rw [toP, Nat.toPNat'_coe, if_pos (by omega)]

lemma superl (g : ℕ+ → ℕ+) (h : ∀ n, f n + 1 < g n) :
    Filter.Tendsto (fun n : ℕ+ => ((g n : ℕ) : ℝ) / ((n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * b)
  refine ⟨M.succPNat, fun n hn => ?_⟩
  have h1 : F n + 1 < g n := by have := h n; exact_mod_cast this
  have h2 := F_two n
  have h3 : M + 1 ≤ (n : ℕ) := by have := hn; exact_mod_cast this
  have hpos : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  rw [le_div_iff₀ hpos]
  have h4 : (n : ℕ) * (n : ℕ) ≤ 2 * (g n : ℕ) := by nlinarith
  have h5 : ((n : ℕ) : ℝ) * ((n : ℕ) : ℝ) ≤ 2 * ((g n : ℕ) : ℝ) := by exact_mod_cast h4
  have h6 : (M : ℝ) + 1 ≤ ((n : ℕ) : ℝ) := by exact_mod_cast h3
  nlinarith

lemma toP_sol (u : ℕ → ℕ) (h1 : ∀ k, 1 ≤ k → F k + 2 ≤ u k)
    (h2 : ∀ k, 1 ≤ k → u k + 2 ≤ F (F k)) (h3 : ∀ k, 1 ≤ k → u k < u (k + 1))
    (h4 : ∀ k, 1 ≤ k → u (F k) = F (u k)) : IsSolution (toP u) := by
  have lo : ∀ n, f n + 1 < toP u n := fun n => by
    rw [← PNat.coe_lt_coe, toP_coe u h1, PNat.add_coe, f_coe]
    have := h1 n n.pos
    simp only [PNat.one_coe]; omega
  refine ⟨superl _ lo, fun n => ?_, fun n => ?_, lo, fun n => ?_, fun n hn => ?_⟩
  · rw [← PNat.coe_lt_coe, toP_coe u h1, toP_coe u h1]
    exact h3 n n.pos
  · apply PNat.coe_injective
    rw [f_coe, toP_coe u h1, toP_coe u h1, f_coe, h4 n n.pos]
  · rw [← PNat.coe_lt_coe, PNat.add_coe, toP_coe u h1, f_coe, f_coe]
    have := h2 n n.pos
    simp only [PNat.one_coe]; omega
  · have e := congrArg PNat.val hn
    have e' : ((toP u n : ℕ+) : ℕ) = n := e
    rw [toP_coe u h1] at e'
    have := h1 n n.pos
    have := F_gt n
    omega

def seq (N : ℕ) (A : ℕ → Bits → ℕ) (b : Bits) : ℕ+ → ℕ+ :=
  toP (fun k => build N A k b)

lemma seq_val (H : Seed N A) (b : Bits) (n : ℕ+) :
    (seq N A b n : ℕ) = build N A n b :=
  toP_coe _ (fun k hk => (bounds H k hk b).1) n

lemma solution_of_seed (H : Seed N A) (b : Bits) : IsSolution (seq N A b) :=
  toP_sol _ (fun k hk => (bounds H k hk b).1) (fun k hk => (bounds H k hk b).2.2)
    (fun k hk => separated H k hk b b) (fun _ hk => anchor H b hk)

def start (k : ℕ) (b : Bits) := F k + 2 + bit b k

lemma start_ok : Seed 0 start := by
  constructor
  · intro k hk he b
    change k ≤ 2 at he
    have hb := bit_bound b k
    have ht : bit (fun _ => true) k = 1 := rfl
    unfold start
    interval_cases k <;> norm_num [F] at * <;> omega
  · intro k hk he b c
    change k+1 ≤ 2 at he
    have hb := bit_bound b k
    unfold start
    rw [F_succ]
    omega
  · intro n hn h; omega

theorem free_bit (m : ℕ+) (hm : m ∈ freePlaces) (b c : Bits) :
    seq 0 start b m = seq 0 start c m ↔ b m = c m := by
  have e : F (idx m) = m → (m : ℕ) ≤ F 0 := by
    intro he
    by_cases h : idx m = 0
    · rw [h] at he; exact he.ge
    exact (hm ⟨idx m, by omega⟩ (PNat.coe_injective he)).elim
  have eqv (x y : ℕ+) : x = y ↔ (x:ℕ) = (y:ℕ) := PNat.coe_injective.eq_iff.symm
  rw [eqv, seq_val start_ok, seq_val start_ok, build]
  split
  · simp [start, bit]; cases b m <;> cases c m <;> decide
  · rw [if_neg (by omega)]
    simp [bit]; cases b m <;> cases c m <;> decide
lemma part2 : freePlaces.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ+ => f n + 1) ?_ ?_
  · intro a b h
    have h1 : f a = f b := add_right_cancel h
    have h2 : F a = F b := congrArg PNat.val h1
    exact PNat.coe_injective (F_mono.injective h2)
  · intro n k h
    have h2 : F k = F n + 1 := congrArg PNat.val h
    have hn := n.pos
    rcases Nat.lt_or_ge (n : ℕ) k with h3 | h3
    · have := F_mono.monotone (show (n : ℕ) + 1 ≤ k from h3)
      rw [F_succ] at this
      omega
    · have := F_mono.monotone h3
      omega

lemma part3 (g h : ℕ+ → ℕ+) (hg : IsSolution g) (hh : IsSolution h)
    (e : ∀ m ∈ freePlaces, g m = h m) : g = h := by
  funext m
  induction m using PNat.strongInductionOn with
  | _ m ih =>
  by_cases hm : m ∈ freePlaces
  · exact e m hm
  · simp only [freePlaces, Set.mem_ofPred_eq, not_forall, not_not] at hm
    obtain ⟨n, rfl⟩ := hm
    have : n < f n := by
      rw [← PNat.coe_lt_coe, f_coe]
      have := F_gt n
      omega
    rw [← hg.commutes, ← hh.commutes, ih n this]

lemma many : Cardinal.mk {g : ℕ+ → ℕ+ // IsSolution g} = Cardinal.continuum := by
  classical
  apply le_antisymm
  · exact (Cardinal.mk_subtype_le _).trans (by simp)
  · rw [← Cardinal.mk_set_nat]
    let code (s : Set ℕ) : Bits := fun i => decide (idx i - 1 ∈ s)
    refine Cardinal.mk_le_of_injective (f := fun s => ⟨_, solution_of_seed start_ok (code s)⟩) ?_
    intro s t h
    ext n
    let j : ℕ+ := f ⟨n+1, by omega⟩ + 1
    have eq : idx j = n+1 := by
      change idx (F (n+1)+1) = n+1
      apply idx_eq <;> first | omega | rw [F_succ (n+1)]; omega
    have free : j ∈ freePlaces := by
      intro x hx
      have h1 := congrArg PNat.val hx
      change F x = F (n+1)+1 at h1
      by_cases lt : (x:ℕ) ≤ n+1
      · have := F_mono.monotone lt; omega
      have := F_mono.monotone (by omega : n+1+1 ≤ (x:ℕ))
      rw [F_succ (n+1)] at this; omega
    have hb := (free_bit j free (code s) (code t)).mp (congrFun (congrArg Subtype.val h) j)
    simpa [code,eq] using hb

lemma independent (m : ℕ+) (hm : m ∈ freePlaces) :
    ∃ g h : ℕ+ → ℕ+, IsSolution g ∧ IsSolution h ∧ g m ≠ h m ∧
      ∀ k ∈ freePlaces, k ≠ m → g k = h k := by
  refine ⟨_, _, solution_of_seed start_ok (fun _ => false),
    solution_of_seed start_ok (fun k => decide (k = (m:ℕ))), ?_, ?_⟩
  · simp [free_bit m hm]
  · intro k hk hkm
    rw [free_bit k hk]
    simp [show (k:ℕ) ≠ m from fun e => hkm (PNat.coe_injective e)]

lemma extend_prefix (N : ℕ+) (a : ℕ+ → ℕ+)
    (h1 : ∀ n, n < f N → a n < a (n + 1))
    (h2 : ∀ n, n ≤ N → f (a n) = a (f n))
    (h3 : ∀ n, n ≤ f N → f n + 1 < a n ∧ a n + 1 < f (f n) ∧ a n ≠ n) :
    ∃ g : ℕ+ → ℕ+, IsSolution g ∧ ∀ n, n ≤ f N → g n = a n := by
  let B : ℕ → Bits → ℕ := fun k _ => a k.toPNat'
  have he : ∀ k : ℕ+, ∀ b, B k b = a k := by simp [B]
  have H : Seed N B := by
    constructor
    · intro k hk hkN b
      lift k to ℕ+ using hk
      rw [he k b]
      exact ⟨(h3 k hkN).1,le_rfl,(h3 k hkN).2.1⟩
    · intro k hk hkN b c
      lift k to ℕ+ using hk
      rw [he k b, show (k:ℕ)+1 = ((k+1:ℕ+):ℕ) from rfl, he (k+1) c]
      exact h1 k hkN
    · intro k hk hkN b
      lift k to ℕ+ using hk
      rw [← f_coe, he (f k) b, he k b]
      exact congrArg PNat.val (h2 k hkN).symm
  refine ⟨_, solution_of_seed H (fun _ => false), fun n hn => PNat.coe_injective ?_⟩
  rw [seq_val H, initial (show (n:ℕ) ≤ F N from hn), he n (fun _ => false)]

end CommutingGrowth

namespace CommutingGrowth
open OMA.S_mo_449289_c2

/-- The further growth question in MathOverflow 449289. -/
def Cubic (g : ℕ+ → ℕ+) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n:ℕ) →
    ((g n : ℕ) : ℝ) ≤ C * ((n:ℕ):ℝ)^3

def Prefix (g : ℕ+ → ℕ+) : Prop :=
  g 1 = 5 ∧ g 2 = 9 ∧ g 3 = 17 ∧ g 4 = 29 ∧
  g 5 = 47 ∧ g 6 = 73 ∧ g 7 = 109 ∧ g 8 = 155

def table (fast : Bool) (k : ℕ) : ℕ :=
  [0,5,9,17,29,47,73,109,155,if fast then 400 else 156,
    if fast then 401 else 157, if fast then 402 else 158,437].getD k 0

def fixed (fast : Bool) (k : ℕ) (_ : Bits) := table fast k

lemma valid_table (fast : Bool) : Seed 4 (fixed fast) := by
  have cert : ∀ t : Bool, ∀ k : Fin 13, 1 ≤ k.val →
      (F k + 2 ≤ table t k ∧ table t k + 2 ≤ F (F k)) ∧
      (k.val + 1 ≤ 12 → table t k < table t (k.val+1)) ∧
      (k.val ≤ 4 → table t (F k) = F (table t k)) := by decide +kernel
  constructor
  · intro k hk hu b
    have h := (cert fast ⟨k,show k < 13 from Nat.lt_succ_of_le hu⟩ hk).1
    exact ⟨h.1, le_rfl, h.2⟩
  · intro k hk hu b c
    change k + 1 ≤ 12 at hu
    exact (cert fast ⟨k, by omega⟩ hk).2.1 hu
  · intro k hk hu b
    exact (cert fast ⟨k, by omega⟩ hk).2.2 hu

def exampleSeq (t : Bool) := seq 4 (fixed t) (fun _ => false)

lemma table_value (t : Bool) (k : ℕ+) (h : (k:ℕ) ≤ 12) :
    (exampleSeq t k : ℕ) = table t k := by
  unfold exampleSeq
  rw [seq_val (valid_table t), initial (show (k:ℕ) ≤ F 4 from h)]
  rfl

lemma agrees (t : Bool) : Prefix (exampleSeq t) := by
  unfold Prefix
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    apply PNat.coe_injective <;> rw [table_value t _ (by decide)] <;> rfl

lemma step_bound {n y : ℕ} (hn : 13 ≤ n) (hy : 4*y ≤ n^3) :
    4 * (F y + 2*n) ≤ (F n)^3 := by
  have h1 := Nat.pow_le_pow_left hy 2
  have h2 := Nat.pow_le_pow_left (show n^2+n+4 ≤ 2*F n by rw [F_two]) 3
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  subst n
  nlinarith only [h1, h2, F_two y, hy, Nat.zero_le m, Nat.zero_le (m^2),
    Nat.zero_le (m^3), Nat.zero_le (m^4), Nat.zero_le (m^5)]

lemma slow_bound (k : ℕ) (hk : 13 ≤ k) (b : Bits) :
    4 * build 4 (fixed false) k b ≤ k^3 := by
  induction k using Nat.strong_induction_on generalizing b with
  | _ k ih =>
  obtain ⟨l,r⟩ := idx_spec k (by omega)
  have t := idx_lt k (by omega)
  generalize idx k = n at l r t
  have hn : 4 ≤ n := by
    by_contra! h
    have := F_mono.monotone (show n+1 ≤ 4 by omega)
    change F (n+1) ≤ 12 at this
    omega
  have bound : ∀ c, 4 * (F (build 4 (fixed false) n c) + 2*n) ≤ k^3 := by
    intro c
    by_cases small : n ≤ 12
    · rw [initial (show n ≤ F 4 from small)]
      have aux : ∀ m : Fin 13, 4 ≤ m.val →
          4*(F (table false m) + 2*m.val) ≤ (max 13 (F m))^3 := by decide +kernel
      exact (aux ⟨n,by omega⟩ hn).trans (Nat.pow_le_pow_left (max_le hk l) 3)
    · exact (step_bound (by omega) (ih n t (by omega) c)).trans (Nat.pow_le_pow_left l 3)
  have trivialBound : 4*(F k+3) ≤ k^3 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
    nlinarith [F_two (13+m)]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [F_succ] at r
  have g := bound b
  have u := bound (fun _ => true)
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [add_zero, anchor (valid_table false) b (by omega)]
    simp only [add_zero] at g
    omega
  · rw [inside _ b hn hi (by omega)]
    have := bit_bound b (F n+i)
    rw [Nat.mul_add, ← Nat.mul_max_mul_left]
    omega

lemma small_growth : Cubic (exampleSeq false) := by
  refine ⟨1, one_pos, 13, fun n hn => ?_⟩
  rw [one_mul]
  unfold exampleSeq
  rw [seq_val (valid_table false)]
  have h := slow_bound n hn (fun _ => false)
  exact_mod_cast (show build 4 (fixed false) n (fun _ => false) ≤ (n:ℕ)^3 by omega)

lemma amplify (x y j : ℕ) (hx : 9 ≤ x) (hy : (8+j)*x^3 ≤ 16*y) :
    (8+(j+1))*(F x)^3 ≤ 16 * F y := by
  have upper : 5*F x ≤ 3*x^2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hx
    nlinarith [F_two (9+m)]
  have h := Nat.mul_le_mul_left (8+(j+1)) (Nat.pow_le_pow_left upper 3)
  have h' := Nat.pow_le_pow_left hy 2
  nlinarith only [h,h',F_two y,Nat.zero_le (x^6),Nat.zero_le (j*x^6),
    Nat.zero_le (j^2*x^6), Nat.zero_le y]

lemma large_growth (g : ℕ+ → ℕ+) (hg : IsSolution g) (h9 : g 9 = 400) :
    ¬ Cubic g := by
  have tower (j : ℕ) : ∃ n : ℕ+, 9+j ≤ (n:ℕ) ∧ (8+j)*(n:ℕ)^3 ≤ 16*(g n:ℕ) := by
    induction j with
    | zero => exact ⟨9, by decide, by rw [h9]; decide⟩
    | succ j ih =>
      obtain ⟨n,hn,h⟩ := ih
      refine ⟨f n, ?_, ?_⟩
      · rw [f_coe]; have := F_gt n; omega
      · rw [← hg.commutes, f_coe, f_coe]
        exact amplify _ _ j (by omega) h
  rintro ⟨C,_,N,hC⟩
  obtain ⟨j,hj⟩ := exists_nat_gt (16*C)
  obtain ⟨n,hn,h⟩ := tower (j+N)
  have h' : (8+((j:ℝ)+N))*((n:ℕ):ℝ)^3 ≤ 16*((g n:ℕ):ℝ) := by exact_mod_cast h
  have pos : 0 < ((n:ℕ):ℝ) := by exact_mod_cast n.pos
  have hlt := mul_lt_mul_of_pos_right (show 16*C < 8+((j:ℝ)+N) by linarith) (pow_pos pos 3)
  linarith only [h', hlt, hC n (by omega)]

theorem growth_split :
    ∃ g h : ℕ+ → ℕ+, IsSolution g ∧ IsSolution h ∧ Prefix g ∧ Prefix h ∧
      g 9 = 156 ∧ h 9 = 400 ∧ Cubic g ∧ ¬ Cubic h := by
  have h : IsSolution (exampleSeq true) := solution_of_seed (valid_table true) _
  have h9 : exampleSeq true 9 = 400 := PNat.coe_injective (table_value true 9 (by decide))
  exact ⟨exampleSeq false, exampleSeq true, solution_of_seed (valid_table false) _,
    h, agrees false, agrees true, PNat.coe_injective (table_value false 9 (by decide)),
    h9, small_growth, large_growth _ h h9⟩

end CommutingGrowth

theorem OMA.solution : type_of% @OMA.S_mo_449289_c2.main := by
  open CommutingGrowth in
  exact ⟨many, part2, part3, independent, extend_prefix⟩

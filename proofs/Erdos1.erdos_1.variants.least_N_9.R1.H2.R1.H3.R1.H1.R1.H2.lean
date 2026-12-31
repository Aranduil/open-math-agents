import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H3_R1_H1_R1
import Mathlib

section

-- Reduction Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H3.R1.H1.R1.H2.R1 of step Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H3.R1.H1.R1.H2
-- Credit: @alanglinais7

/-! The exhaustive collision search for this slice of screened nine-element
candidates is too large for one kernel check, so the slice is cut along the
second largest element into pieces of bounded search size. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-- Candidates with largest element 159, second largest 146. -/
def H1 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 159 ≤ a → a ≤ 159 → 146 ≤ b → b ≤ 146 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Candidates with largest element 159, second largest 147. -/
def H2 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 159 ≤ a → a ≤ 159 → 147 ≤ b → b ≤ 147 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 a b C ha0 ha1 hb0 hb1 hba hC hCs hx hsq hsum
  by_cases c1 : b ≤ 146
  · exact h1 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs hx hsq hsum
  exact h2 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs hx hsq hsum

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H3_R1_H1_R1_H2_R1

end

section

/-! Search engine for nine-element sum-distinct sets, parametrised by the maximum N.
The bounds part (rank, envelope, certified stages) is adapted from the merged reduction
Erdos1.erdos_1.variants.least_N_9.R1.H2.R1; all credit for it goes to the authors of that
reduction. The search itself is a scalar free-mask descent written with raw Nat
operations so that the kernel evaluates it quickly. -/

namespace OMA.SumDistinct9

open Finset

/-- Carrier of a kernel-decided fact. Facts stated as definitions of this type are
checked one after the other, which keeps memory low. -/
structure Holds (p : Prop) : Type where
  out : p

def rank (A : Finset ℕ) (t : ℤ) : ℕ :=
  ∑ S ∈ A.powerset, if ((S.sum id : ℕ) : ℤ) ≤ t then 1 else 0

theorem rank_insert {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) (t : ℤ) :
    rank (insert a A) t = rank A t + rank A (t - a) := by
  unfold rank
  rw [sum_powerset_insert ha]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_insert (fun hh => ha (mem_powerset.mp hs hh)), id_eq, Nat.cast_add]
  change (if (a : ℤ) + ↑(s.sum id : ℕ) ≤ t then _ else _) =
    (if ↑(s.sum id : ℕ) ≤ t - ↑a then _ else _)
  split_ifs <;> omega

theorem rank_mono (A : Finset ℕ) {s t : ℤ} (h : s ≤ t) : rank A s ≤ rank A t := by
  unfold rank
  apply sum_le_sum
  intro S _
  split_ifs <;> omega

theorem rank_le (A : Finset ℕ) (t : ℤ) : rank A t ≤ 2 ^ A.card := by
  unfold rank
  calc
    _ ≤ ∑ _S ∈ A.powerset, 1 := sum_le_sum fun S _ => by split_ifs <;> omega
    _ = _ := by simp

def sums (A : Finset ℕ) := A.powerset.image (fun S => ((S.sum id : ℕ) : ℤ))

theorem rank_count {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N) (t : ℤ) :
    rank A t = ((sums A).filter (· ≤ t)).card := by
  have inj : Set.InjOn (fun S : Finset ℕ => ((S.sum id : ℕ) : ℤ)) (A.powerset : Set _) := by
    intro S hs T ht he
    change ((S.sum id : ℕ) : ℤ) = ((T.sum id : ℕ) : ℤ) at he
    exact congrArg Subtype.val (@h.2 ⟨S, hs⟩ ⟨T, ht⟩ (Int.ofNat_inj.mp he))
  rw [card_filter]
  unfold rank sums
  rw [sum_image inj]

theorem window {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (t : ℤ) (w : ℕ) : rank A (t+w) ≤ rank A t + w := by
  rw [rank_count h, rank_count h]
  let B := sums A
  have hs : B.filter (· ≤ t+w) ⊆ B.filter (· ≤ t) ∪ Ioc t (t+w) := by
    intro x hx
    obtain ⟨hx, hhi⟩ := mem_filter.mp hx
    by_cases hl : x ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hhi⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  simpa [B] using hh

theorem exists_rank {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    {m : ℕ} (hm : m ≤ 2 ^ A.card) : ∃ t : ℤ, rank A t = m := by
  have htotal : rank A (A.sum id : ℕ) = 2 ^ A.card := by
    unfold rank
    have he (s : Finset ℕ) (hs : s ∈ A.powerset) : ((s.sum id : ℕ) : ℤ) ≤ (A.sum id : ℕ) := by
      exact_mod_cast sum_le_sum_of_subset (mem_powerset.mp hs)
    rw [sum_congr rfl (fun s hs => if_pos (he s hs))]
    simp
  have hex : ∃ n : ℕ, m ≤ rank A ((n:ℤ)-1) :=
    ⟨A.sum id+1, by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, htotal] using hm⟩
  let n := Nat.find hex
  have hn : m ≤ rank A ((n:ℤ)-1) := Nat.find_spec hex
  refine ⟨(n:ℤ)-1, le_antisymm ?_ hn⟩
  cases heq : n with
  | zero =>
    unfold rank
    rw [sum_eq_zero (fun S _ => if_neg (by omega : ¬ ((S.sum id : ℕ) : ℤ) ≤ (0:ℕ)-1))]
    omega
  | succ k =>
    have hlt : ¬ m ≤ rank A ((k:ℤ)-1) := Nat.find_min hex (by change k < n; omega)
    have hw := window h ((k:ℤ)-1) 1
    simp only [Nat.cast_one, sub_add_cancel] at hw
    simpa [heq] using (show rank A (k:ℤ) ≤ m by omega)

def row : ℕ → ℕ
  | 0 => 0x400
  | 1 => 0x200800
  | 2 => 0x40100400c00
  | 3 => 0x8020080200701c0601000
  | 4 => 0x10040100401003c0f03c0e0380d02c0b0280801400
  | 5 => 0x2008020080200801f07c1f07c1e0781e0741d0701a0681a06419060160581504c100400f0340a01800
  | 6 => 0x401004010040100400fc3f0fc3f0fc3e0f83e0f83d0f43d0f03c0ec390e4390e4380e0380dc370d8340d0340cc330c8300c02f0b42a0a82a0a4290a0260982508c200801f0741a05816054130400c01c00
  | 7 => 0x802008020080200802007f1fc7f1fc7f1fc7e1f87e1f87e1f47d1f47d1f07c1f07b1ec7a1e0781e0781e0771dc771dc761d8761d4751d0721c8721c8711c4711c0701bc6d1b46d1b06c1ac691a4681986318c6318c6218862184611805e1785e1745d1705a1685915c541505414c53148501404f1344a1284911c44100401003f0fc3e0f03c0ec390d8360d4330c02c0b02b0a4260881d0741c0681704c0e02000
  | 8 => 0x100401004010040100401003fcff3fcff3fcff3fcfe3f8fe3f8fe3f8fd3f4fd3f4fd3f0fc3f0fc3ecfb3ecfa3e8f93dcf73dcf73dcf73d8f63d8f63d8f53d4f53d4f43d0f43ccf33c8f03c0f03c0f03bcef3bcef3b8ee3b8ed3b4ec3a8ea3a8ea3a4e93a4e83a0e7394e5394e4390e3384e1380de36cdb36cdb36cda368da368d9364d9360d835cd5354d5354d4350d434cd3348d0340d033ccf338cc330cb324c6318c6318c5314c5310c430cc1304c1300c02fcbd2f4bc2e8b72dcb72d8b62d4b32ccb22c0ad2b4ac2a8a728ca328ca3288a2288a1284a02789e2789d2749c2689a26497250942509324c922409023c8d2288a2248721080200801fc7f1f87c1f07b1e4761d8751cc701b06c1ac69198621745d1745c1705b164591605614c53148501344912448118430fc3a0e8390dc340c02b094250902207c1b0581002400
  | _ => 0

def expand (n m : ℕ) := ((row n) >>> (10*m)) % 1024

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : p n = true ∧ every p n = true := by simpa only [every, Bool.and_eq_true] using h
    by_cases he : i=n
    · simpa [he] using hh.1
    · exact ih hh.2 (by omega)

theorem every_intro {p : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → p i = true) :
    every p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [every,Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n),ih fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- The same test on the block lo, lo+1, ..., lo+n-1. -/
def everyFrom (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (lo+n) && everyFrom p lo n

theorem every_zero (p : ℕ → Bool) : every p 0 = true := rfl

theorem every_append {p : ℕ → Bool} {a : ℕ} (n : ℕ) (h1 : every p a = true)
    (h2 : everyFrom p a n = true := by decide +kernel) : every p (a+n) = true := by
  induction n with
  | zero => exact h1
  | succ n ih =>
    have hh : p (a+n) = true ∧ everyFrom p a n = true := by
      simpa only [everyFrom,Bool.and_eq_true] using h2
    change every p (a+n+1) = true
    simp only [every,Bool.and_eq_true]
    exact ⟨hh.1,ih hh.2⟩

def rowCheck (n : ℕ) : Bool :=
  every (fun i => every (fun j => decide
    (expand (n+1) (i+j) ≤ expand n i + max i (expand n j))) (i+1)) (2^n+1)

theorem rowsChecked : every rowCheck 8 = true := by decide +kernel

theorem step_table (n : Fin 8) (i j : Fin (2^n.val+1)) (h : j ≤ i) :
    expand (n.val+1) (i.val+j.val) ≤ expand n.val i.val + max i.val (expand n.val j.val) := by
  have hx := every_spec rowsChecked n.isLt
  exact of_decide_eq_true (every_spec (every_spec (p := fun i => _) (show
    every _ (2^n.val+1) = true from hx) i.isLt) (Nat.lt_succ_of_le h))

theorem growth (A : Finset ℕ) (w : ℕ) (hw : ∀ x ∈ A, x ≤ w)
    (h8 : A.card ≤ 8) (t : ℤ) : expand A.card (rank A t) ≤ rank A (t+w) := by
  induction A using Finset.induction_on generalizing t with
  | empty =>
    simp only [rank, powerset_empty, sum_singleton, sum_empty, Nat.cast_zero, card_empty]
    split_ifs <;> first | decide | omega
  | @insert a A ha ih =>
    have hb : ∀ x ∈ A, x ≤ w := fun x hx => hw _ (mem_insert_of_mem hx)
    have haw := hw _ (mem_insert_self a A)
    rw [card_insert_of_notMem ha] at h8 ⊢
    rw [rank_insert ha, rank_insert ha]
    let i := rank A t
    let j := rank A (t-a)
    have ji : j ≤ i := rank_mono A (by omega)
    have hi := rank_le A t
    have hj := rank_le A (t-a)
    have hh := step_table ⟨A.card,by omega⟩ ⟨i, Nat.lt_succ_of_le hi⟩
      ⟨j,Nat.lt_succ_of_le hj⟩ ji
    have hb0 := ih hb (by omega) t
    have hb1 := ih hb (by omega) (t-a)
    have hs := rank_mono A (show t ≤ t + w - a by omega)
    have he : t - a + w = t + w - a := by ring
    rw [he] at hb1
    exact hh.trans (Nat.add_le_add hb0 (max_le hs hb1))


def minFrom (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 512
  | n+1 => min (f (lo+n)) (minFrom f lo n)

theorem minFrom_le (f : ℕ → ℕ) (lo n a : ℕ) (hlo : lo ≤ a) (hi : a < lo+n) :
    minFrom f lo n ≤ f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a = lo+n
    · rw [h]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

def envelope (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m - m
  | k+1,m,b =>
    let n := r+k
    minFrom (fun j =>
      let i := m-j
      let lo := expand n i-i
      let other := max (i-j) (expand n j-j)
      if lo+other ≤ b then
        minFrom (fun d => envelope r k i d + envelope r k j (b-d)) lo (b-other+1-lo)
      else 512) (m-2^n) (m/2+1-(m-2^n))

theorem envelope_sound (P B : Finset ℕ) (hd : Disjoint P B)
    (r w M : ℕ) (hr : B.card = r) (hr8 : r ≤ 8) (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M)
    (hP : ∀ x ∈ P, x ≤ M) (hsize : (P ∪ B).card ≤ 9) (t : ℤ) (b : ℕ)
    (hwin : rank (P ∪ B) (t+M) ≤ rank (P ∪ B) t+b) :
    envelope r P.card (rank (P ∪ B) t) b + rank (P ∪ B) t ≤ rank (P ∪ B) (t+w) := by
  induction P using Finset.induction_on generalizing b t with
  | empty =>
    simp only [empty_union,card_empty,envelope] at *
    have hh := growth B w hw (by omega) t
    rw [hr] at hh
    have hg := rank_mono B (show t ≤ t+w by omega)
    omega
  | @insert a P ha ih =>
    let U := P ∪ B
    have haB : a ∉ B := fun hx => disjoint_left.mp hd (mem_insert_self _ _) hx
    have haU : a ∉ U := fun hx => (mem_union.mp hx).elim ha haB
    have hdis : Disjoint P B := hd.mono_left (subset_insert _ _)
    have hcard : U.card = r+P.card := by rw [card_union_of_disjoint hdis,hr,Nat.add_comm]
    have hsmall : U.card ≤ 8 := by
      rw [insert_union,card_insert_of_notMem haU] at hsize
      omega
    have hU : ∀ x ∈ U, x ≤ M := by
      intro x hx
      exact (mem_union.mp hx).elim (fun h => hP _ (mem_insert_of_mem h)) (fun h => (hw _ h).trans hwM)
    have haM := hP _ (mem_insert_self _ _)
    let i := rank U t
    let j := rank U (t-a)
    let d := rank U (t+M)-i
    have hji : j ≤ i := rank_mono U (by omega)
    have hi := rank_le U t
    rw [hcard] at hi
    have h0 := growth U M hU hsmall t
    have h1 := growth U M hU hsmall (t-a)
    rw [hcard] at h0 h1
    have g0 := rank_mono U (show t ≤ t+M by omega)
    have g1 := rank_mono U (show t ≤ t+M-a by omega)
    have eqShift (z : ℕ) : t-a+z = t+z-a := by ring
    rw [eqShift] at h1
    rw [insert_union,rank_insert haU,rank_insert haU] at hwin
    change rank U (t+M) + rank U (t+M-a) ≤ i+j+b at hwin
    change expand (r+P.card) i ≤ rank U (t+M) at h0
    change expand (r+P.card) j ≤ rank U (t+M-a) at h1
    change i ≤ rank U (t+M) at g0
    change i ≤ rank U (t+M-a) at g1
    let L := expand (r+P.card) i-i
    let K := max (i-j) (expand (r+P.card) j-j)
    have hdlo : L ≤ d := by dsimp [L,d]; omega
    have hdhi : d+K ≤ b := by dsimp [d,K]; omega
    have e0 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) t d (by
      change rank U (t+M) ≤ i+d; dsimp [d]; omega)
    have e1 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) (t-a) (b-d) (by
      rw [eqShift]; change rank U (t+M-a) ≤ j+(b-d); dsimp [d]; omega)
    rw [eqShift] at e1
    rw [insert_union,rank_insert haU,rank_insert haU,card_insert_of_notMem ha]
    change envelope r (P.card+1) (i+j) b + (i+j) ≤ rank U (t+w) + rank U (t+w-a)
    unfold envelope
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    change (if L+K ≤ b then minFrom _ L (b-K+1-L) else 512) + (i+j) ≤ _
    rw [if_pos (by omega)]
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ d hdlo (by omega)) _) ?_
    change envelope r P.card i d + i ≤ rank U (t+w) at e0
    change envelope r P.card j (b-d) + j ≤ rank U (t+w-a) at e1
    omega


def bell (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let lo := expand n i-i
    let other := max (i-j) (expand n j-j)
    if lo+other ≤ b then minFrom (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
    else 512) (m-2^n) (m/2+1-(m-2^n))

theorem minFrom_mono (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) (a l : ℕ) :
    minFrom f a l ≤ minFrom g a l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact min_le_min (h _) ih

theorem bell_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bell n m b f ≤ bell n m b g := by
  apply minFrom_mono
  intro j
  dsimp only
  split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def digit (x i : ℕ) := (x >>> (8*i)) % 256

def stageRow (s : ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  if m < s.1 then 0 else (s.2.2.2 >>> (s.2.2.1*(m-s.1))) % (1 <<< s.2.2.1)

def lookup (s : ℕ × ℕ × ℕ × ℕ) (m b : ℕ) : ℕ :=
  let v := stageRow s m
  let lo := digit v 0
  if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0

def verifyStage (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  every (fun m =>
    let v := stageRow s m
    every (fun j =>
      let z := digit v (2+j)
      if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)) s.2.1

/-- One row of verifyStage, so that a stage can be checked in blocks of rows. -/
def rowOK (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (m : ℕ) : Bool :=
  let v := stageRow s m
  every (fun j =>
    let z := digit v (2+j)
    if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)

theorem verifyStage_of_rows {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ} {n : ℕ}
    (h : every (rowOK s f) n = true) (hn : s.2.1 = n := by rfl) : verifyStage s f = true := by
  subst hn
  exact h

theorem lookup_le {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ}
    (h : verifyStage s f = true) (m b : ℕ) : lookup s m b ≤ f m b := by
  let v := stageRow s m
  let lo := digit v 0
  unfold lookup
  change (if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0) ≤ _
  split_ifs with hb
  · have row := every_spec (p := fun m => _) (show every _ s.2.1 = true from h) hb.1
    change every (fun j => if digit v (2+j) == 0 then true else
      decide (digit v (2+j) ≤ f m (lo+j))) (digit v 1) = true at row
    have cell := every_spec row (i := b-lo) (by omega)
    by_cases hz : digit v (2+(b-lo))=0
    · rw [hz]; omega
    · simp only [beq_iff_eq,if_neg hz,decide_eq_true_eq] at cell
      rwa [show lo+(b-lo)=b by omega] at cell
  · omega


def certified (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m-m
  | k+1,m,b => lookup (st r (k+1)) m b

def verifiedLayers (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) :=
  every (fun k => verifyStage (st r (k+1))
    (fun m b => bell (r+k) m b (certified st r k))) 8

/-- The layers can be checked one stage at a time (smaller kernel computations). -/
theorem verifiedLayers_intro (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (h : ∀ k, k < 8 → verifyStage (st r (k+1))
      (fun m b => bell (r+k) m b (certified st r k)) = true) :
    verifiedLayers st r = true := every_intro h

theorem certified_le (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r k m b : ℕ) (hk : k ≤ 8)
    (h : verifiedLayers st r = true) :
    certified st r k m b ≤ envelope r k m b := by
  induction k generalizing m b with
  | zero => exact le_rfl
  | succ k ih =>
    have hrow := every_spec (p := fun k => _) (show every _ 8 = true from h) (i := k) (by omega)
    exact (lookup_le hrow m b).trans (bell_mono _ _ _ fun i d => ih i d (by omega))

/-- Lower bound on the maximum of an r-element subset, from the certified envelope. -/
theorem bound_on_subset {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bound : ℕ → ℕ} {N : ℕ}
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → bound r ≤ certified st r (9-r) (cut r) N)
    {A B : Finset ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hc : A.card = 9) (hB : B ⊆ A) (hne : B.Nonempty) (h8 : B.card ≤ 8) :
    bound B.card ≤ B.max' hne := by
  let r := B.card
  have hr : 1 ≤ r := card_pos.mpr hne
  have hr8 : r ≤ 8 := h8
  have hm : cut r ≤ 512 := hcut r hr hr8
  obtain ⟨t,ht⟩ := exists_rank h (m := cut r) (by rw [hc]; exact hm)
  let P := A \ B
  have hU : P ∪ B = A := sdiff_union_of_subset hB
  have hp : P.card = 9-r := by rw [card_sdiff_of_subset hB,hc]
  let w := B.max' hne
  have hwM := (mem_Icc.mp (h.1 (hB (max'_mem B hne)))).2
  have hh := envelope_sound P B disjoint_sdiff_self_left r w N rfl h8
    (fun x hx => le_max' B x hx) hwM
    (fun _ hx => (mem_Icc.mp (h.1 (mem_sdiff.mp hx).1)).2) (by rw [hU,hc]) t N
    (by rw [hU]; exact window h _ _)
  rw [hU,hp,ht] at hh
  have hwidth := window h t w
  rw [ht] at hwidth
  have hb := (hcert r hr hr8).trans (certified_le st _ _ _ _ (by omega) (hv r hr hr8))
  change bound r ≤ w
  omega


/- Fast search engine: free masks, raw kernel-accelerated Nat operations, and
continuation-passing descent written with Nat.rec. -/

/-- Mask of the empty prefix: every offset in [-1450, 1450] is free except 0. -/
def FZ (c : Nat) : Nat := Nat.sub (Nat.sub (Nat.pow 2 (2*c+1)) 1) (Nat.pow 2 c)

def F0 : Nat := FZ 1450

/-- Add the element a, given as p = 2^a. -/
def fcommon (F p : Nat) : Nat := Nat.land (Nat.land F (Nat.mul F p)) (Nat.div F p)

/-- Candidates x with l = 2^lo ≤ 2^x < p = 2^hi that are free in F. -/
def fopts (l p F : Nat) : Nat := Nat.land (Nat.shiftRight F 1450) (Nat.sub p l)

/-- Existential over the set bits of bits, lowest first, in continuation-passing style. -/
noncomputable def pickK (q : Nat → Bool → Bool) (fuel bits : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun bits => Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits)
    (fun _ ih bits => Nat.rec (motive := fun _ => Bool) k
        (fun m _ => q (Nat.sub bits (Nat.land bits m)) (ih (Nat.land bits m))) bits) fuel bits

noncomputable def k1 (l1 p F : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts l1 p F)

noncomputable def levelK (nxt : Nat → Nat → Bool → Bool) (l p F : Nat) (k : Bool) : Bool :=
  pickK (fun q k' => nxt q (fcommon F q) k') 160 (fopts l p F) k

noncomputable def k2 (l1 l2 : Nat) := levelK (k1 l1) l2
noncomputable def k3 (l1 l2 l3 : Nat) := levelK (k2 l1 l2) l3
noncomputable def k4 (l1 l2 l3 l4 : Nat) := levelK (k3 l1 l2 l3) l4
noncomputable def k5 (l1 l2 l3 l4 l5 : Nat) := levelK (k4 l1 l2 l3 l4) l5
noncomputable def k6 (l1 l2 l3 l4 l5 l6 : Nat) := levelK (k5 l1 l2 l3 l4 l5) l6
noncomputable def k7 (l1 l2 l3 l4 l5 l6 l7 : Nat) := levelK (k6 l1 l2 l3 l4 l5 l6) l7
noncomputable def k8 (l1 l2 l3 l4 l5 l6 l7 l8 : Nat) := levelK (k7 l1 l2 l3 l4 l5 l6 l7) l8

theorem pickK_zero (q : Nat → Bool → Bool) (bits : Nat) (k : Bool) :
    pickK q 0 bits k = Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits := rfl

theorem pickK_succ_zero (q : Nat → Bool → Bool) (n : Nat) (k : Bool) :
    pickK q (n+1) 0 k = k := rfl

theorem pickK_succ_succ (q : Nat → Bool → Bool) (n m : Nat) (k : Bool) :
    pickK q (n+1) (m+1) k =
      q ((m+1) - ((m+1) &&& m)) (pickK q n ((m+1) &&& m) k) := rfl

/-- Clearing the lowest set bit keeps every other set bit. -/
theorem low_bit (b : ℕ) : ∀ i, (b+1).testBit i = true →
    ((b+1) &&& b).testBit i = true ∨ (b+1) - ((b+1) &&& b) = 2^i := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i hi
    rcases Nat.even_or_odd' b with ⟨h,hb | hb⟩
    · -- b+1 = 2h+1 is odd
      have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,show (b+1)/2 = b/2 by omega]
          simp
      rw [e]
      cases i with
      | zero => right; simp
      | succ i =>
        left
        rw [Nat.testBit_succ] at hi ⊢
        rwa [show (b+1)/2 = b/2 by omega] at hi
    · -- b+1 = 2(h+1) is even
      have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega,show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega,Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        rw [Nat.testBit_succ,show (b+1)/2 = h+1 by omega] at hi
        rcases ih h (by omega) i hi with h1 | h1
        · left
          rw [Nat.testBit_succ,show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]
          exact h1
        · right
          rw [pow_succ]
          omega

theorem pickK_true {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) :
    ∀ fuel bits, pickK q fuel bits true = true := by
  intro fuel
  induction fuel with
  | zero => intro bits; cases bits <;> rfl
  | succ n ih =>
    intro bits
    cases bits with
    | zero => rfl
    | succ m => rw [pickK_succ_succ,ih]; exact hq _

theorem pickK_complete {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) {i : ℕ}
    (hi : ∀ k, q (2^i) k = true) :
    ∀ fuel bits k, bits.testBit i = true → pickK q fuel bits k = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m => rfl
  | succ n ih =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m =>
      rw [pickK_succ_succ]
      rcases low_bit m i hb with h | h
      · rw [ih _ k h]; exact hq _
      · rw [h]; exact hi _

/-- A clear bit n of the free mask F of P, inside the window, is a signed difference of
two subset sums of P (shifted by the centre 1450). -/
def FreeSound (P : Finset ℕ) (F : ℕ) : Prop :=
  ∀ n, P.sum id ≤ n → n + P.sum id ≤ 2900 → F.testBit n = false →
    ∃ S ⊆ P, ∃ T ⊆ P, n + T.sum id = 1450 + S.sum id

theorem FZ_bit (c n : ℕ) (hn : n ≤ 2*c) (hb : (FZ c).testBit n = false) : n = c := by
  have hx : 0 < 2^c := Nat.two_pow_pos c
  have e1 : (2:ℕ)^(2*c+1) = 2^(c+1) * 2^c := by rw [← pow_add]; congr 1; omega
  have e2 : (2:ℕ)^(c+1) = 2 * 2^c := by rw [pow_succ,mul_comm]
  have e : FZ c = 2^(c+1) * (2^c-1) + (2^c-1) := by
    change 2^(2*c+1) - 1 - 2^c = _
    rw [e1,Nat.mul_sub,mul_one]
    have h3 : 2^(c+1) ≤ 2^(c+1) * 2^c := Nat.le_mul_of_pos_right _ hx
    generalize 2^(c+1) * 2^c = y at *
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  have hlt : 2^c-1 < 2^(c+1) := by
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  rw [e,Nat.testBit_two_pow_mul_add _ hlt] at hb
  split_ifs at hb with h
  · simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hb; omega
  · simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hb; omega

theorem free_empty : FreeSound ∅ F0 := by
  intro n _ hn hb
  simp only [sum_empty,Nat.add_zero] at hn
  have h := FZ_bit 1450 n (by omega) hb
  refine ⟨∅,Subset.rfl,∅,Subset.rfl,?_⟩
  simp only [sum_empty,Nat.add_zero]
  omega

theorem fcommon_bit (F a n : ℕ) : (fcommon F (2^a)).testBit n =
    (F.testBit n && (decide (a ≤ n) && F.testBit (n-a)) && F.testBit (a+n)) := by
  have e : fcommon F (2^a) = F &&& (F <<< a) &&& (F >>> a) := by
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]; rfl
  rw [e]
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,ge_iff_le]

theorem free_insert {P : Finset ℕ} {F a : ℕ} (h : FreeSound P F) (ha : a ∉ P) :
    FreeSound (insert a P) (fcommon F (2^a)) := by
  intro n h1 h2 hb
  have hs : (insert a P).sum id = a + P.sum id := sum_insert ha
  rw [hs] at h1 h2
  rw [fcommon_bit] at hb
  have hle : a ≤ n := by omega
  simp only [hle,decide_true,Bool.true_and,Bool.and_eq_false_iff] at hb
  rcases hb with (hb | hb) | hb
  · obtain ⟨S,hS,T,hT,he⟩ := h n (by omega) (by omega) hb
    exact ⟨S,hS.trans (subset_insert _ _),T,hT.trans (subset_insert _ _),he⟩
  · obtain ⟨S,hS,T,hT,he⟩ := h (n-a) (by omega) (by omega) hb
    refine ⟨insert a S,insert_subset_insert _ hS,T,hT.trans (subset_insert _ _),?_⟩
    have hs' : (insert a S).sum id = a + S.sum id := sum_insert (fun hx => ha (hS hx))
    rw [hs']
    omega
  · obtain ⟨S,hS,T,hT,he⟩ := h (a+n) (by omega) (by omega) hb
    refine ⟨S,hS.trans (subset_insert _ _),insert a T,insert_subset_insert _ hT,?_⟩
    have hs' : (insert a T).sum id = a + T.sum id := sum_insert (fun hx => ha (hT hx))
    rw [hs']
    omega

theorem fopts_bit {lo hi F x : ℕ} (h1 : lo ≤ x) (h2 : x < hi)
    (hf : F.testBit (1450+x) = true) : (fopts (2^lo) (2^hi) F).testBit x = true := by
  have e : fopts (2^lo) (2^hi) F = (F >>> 1450) &&& (2^hi - 2^lo) := rfl
  have e2 : 2^hi - 2^lo = 2^lo * (2^(hi-lo) - 1) := by
    rw [Nat.mul_sub,mul_one,← pow_add]
    congr 2
    omega
  rw [e,e2,Nat.testBit_and,Nat.testBit_shiftRight,hf,Nat.testBit_two_pow_mul]
  simp only [Nat.testBit_two_pow_sub_one,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
  omega

/-- The standing assumptions: A is a nine-element set with distinct subset sums inside
[1,N], N ≤ 160, and bd r bounds the largest of any r elements from below. -/
def Ctx (A : Finset ℕ) (N : ℕ) (bd : ℕ → ℕ) : Prop :=
  Erdos1.IsSumDistinctSet A N ∧ A.card = 9 ∧ N ≤ 160 ∧
    ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 → bd B.card ≤ B.max' hne

theorem free_allowed {A P : Finset ℕ} {N F x : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
    (hP : P ⊆ A) (hF : FreeSound P F) (hxP : x ∉ P) (hxA : x ∈ A) :
    F.testBit (1450+x) = true := by
  obtain ⟨h,hc,hN,_⟩ := c
  have hsum : (insert x P).sum id ≤ 1440 := by
    have hsub : insert x P ⊆ A := insert_subset_iff.mpr ⟨hxA,hP⟩
    have h1 : (insert x P).sum id ≤ A.sum id := sum_le_sum_of_subset hsub
    have h2 : A.sum id ≤ A.card • N :=
      sum_le_card_nsmul A id N fun y hy => (mem_Icc.mp (h.1 hy)).2
    rw [hc,smul_eq_mul] at h2
    omega
  have hs : (insert x P).sum id = x + P.sum id := sum_insert hxP
  rw [hs] at hsum
  by_contra hb
  obtain ⟨S,hS,T,hT,he⟩ := hF (1450+x) (by omega) (by omega) (by simpa using hb)
  have hT' : insert x T ⊆ A := insert_subset_iff.mpr ⟨hxA,hT.trans hP⟩
  have hSum : S.sum id = (insert x T).sum id := by
    have hs' : (insert x T).sum id = x + T.sum id := sum_insert (fun hx => hxP (hT hx))
    rw [hs']
    omega
  have eqST := congrArg Subtype.val (@h.2 ⟨S,mem_powerset.mpr (hS.trans hP)⟩
    ⟨insert x T,mem_powerset.mpr hT'⟩ hSum)
  change S = insert x T at eqST
  exact hxP (hS (eqST.symm ▸ mem_insert_self x T))

/-- Search state: j further elements of A, all below hi, remain to be chosen, and F is a
sound free mask of the chosen ones. -/
def St (A : Finset ℕ) (j hi F : ℕ) : Prop :=
  ∃ B P : Finset ℕ, B.card = j ∧ B ⊆ A ∧ P ⊆ A ∧ Disjoint B P ∧ FreeSound P F ∧
    ∀ x ∈ B, x < hi

theorem st_step {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j hi F : ℕ}
    (hj : j+1 ≤ 8) (h : St A (j+1) hi F) :
    ∃ a, bd (j+1) ≤ a ∧ a < hi ∧ F.testBit (1450+a) = true ∧
      St A j a (fcommon F (Nat.pow 2 a)) := by
  obtain ⟨B,P,hk,hB,hP,hdis,hF,hhi⟩ := h
  have hne : B.Nonempty := card_pos.mp (by omega)
  have ha := max'_mem B hne
  have haP : B.max' hne ∉ P := disjoint_left.mp hdis ha
  have hl := c.2.2.2 B hB hne (by omega)
  rw [hk] at hl
  refine ⟨B.max' hne,hl,hhi _ ha,free_allowed c hP hF haP (hB ha),
    B.erase (B.max' hne),insert (B.max' hne) P,?_,(erase_subset _ _).trans hB,
    insert_subset_iff.mpr ⟨hB ha,hP⟩,?_,free_insert hF haP,?_⟩
  · rw [card_erase_of_mem ha,hk]; rfl
  · refine disjoint_left.mpr fun x hx hp => ?_
    exact (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx
    exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

def Complete (A : Finset ℕ) (j : ℕ) (nxt : Nat → Nat → Bool → Bool) : Prop :=
  ∀ hi F, St A j hi F → ∀ k, nxt (Nat.pow 2 hi) F k = true

def Mono (nxt : Nat → Nat → Bool → Bool) : Prop := ∀ p F, nxt p F true = true

theorem level_mono {nxt : Nat → Nat → Bool → Bool} (hm : Mono nxt) (l : ℕ) :
    Mono (levelK nxt l) := fun _ F => pickK_true (fun q => hm q (fcommon F q)) _ _

/-- A chunk: the next element a lies in [lo,hi). -/
theorem range_true {A : Finset ℕ} {j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A j nxt) (hm : Mono nxt) {lo hi a F : ℕ} (h1 : lo ≤ a) (h2 : a < hi)
    (hf : F.testBit (1450+a) = true) (hst : St A j a (fcommon F (Nat.pow 2 a))) (k : Bool) :
    levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F k = true :=
  pickK_complete (q := fun q k' => nxt q (fcommon F q) k') (fun q => hm q (fcommon F q))
    (fun k' => hc a _ hst k') _ _ _ (fopts_bit h1 h2 hf)

theorem level_complete {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j : ℕ}
    (hj : j+1 ≤ 8) {nxt : Nat → Nat → Bool → Bool} (hc : Complete A j nxt) (hm : Mono nxt) :
    Complete A (j+1) (levelK nxt (Nat.pow 2 (bd (j+1)))) := by
  intro hi F h k
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c hj h
  exact range_true hc hm h1 h2 hf hst k

theorem k1_mono (l : ℕ) : Mono (k1 l) := by
  intro p F
  unfold k1
  cases fopts l p F <;> rfl

theorem k1_complete {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) :
    Complete A 1 (k1 (Nat.pow 2 (bd 1))) := by
  intro hi F h k
  obtain ⟨a,h1,h2,hf,_⟩ := st_step c (by decide) h
  have hb := fopts_bit h1 h2 hf
  change (fopts (2^(bd 1)) (2^hi) F).testBit a = true at hb
  change Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts (2^(bd 1)) (2^hi) F) = true
  cases he : fopts (2^(bd 1)) (2^hi) F with
  | zero => rw [he] at hb; simp at hb
  | succ m => rfl

theorem st_start {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) (hN : N ∈ A) :
    St A 8 N (fcommon F0 (Nat.pow 2 N)) := by
  refine ⟨A.erase N,{N},?_,erase_subset _ _,singleton_subset_iff.mpr hN,?_,?_,?_⟩
  · rw [card_erase_of_mem hN,c.2.1]
  · simp
  · exact free_insert free_empty (notMem_empty _)
  · intro x hx
    exact lt_of_le_of_ne (mem_Icc.mp (c.1.1 (mem_of_mem_erase hx))).2 (mem_erase.mp hx).1

theorem k2_mono (l1 l2 : ℕ) : Mono (k2 l1 l2) := level_mono (k1_mono l1) l2
theorem k3_mono (l1 l2 l3 : ℕ) : Mono (k3 l1 l2 l3) := level_mono (k2_mono l1 l2) l3
theorem k4_mono (l1 l2 l3 l4 : ℕ) : Mono (k4 l1 l2 l3 l4) := level_mono (k3_mono l1 l2 l3) l4
theorem k5_mono (l1 l2 l3 l4 l5 : ℕ) : Mono (k5 l1 l2 l3 l4 l5) :=
  level_mono (k4_mono l1 l2 l3 l4) l5
theorem k6_mono (l1 l2 l3 l4 l5 l6 : ℕ) : Mono (k6 l1 l2 l3 l4 l5 l6) :=
  level_mono (k5_mono l1 l2 l3 l4 l5) l6
theorem k7_mono (l1 l2 l3 l4 l5 l6 l7 : ℕ) : Mono (k7 l1 l2 l3 l4 l5 l6 l7) :=
  level_mono (k6_mono l1 l2 l3 l4 l5 l6) l7

section
variable {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
include c

theorem k2_complete : Complete A 2 (k2 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))) :=
  level_complete c (by decide) (k1_complete c) (k1_mono _)
theorem k3_complete :
    Complete A 3 (k3 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3))) :=
  level_complete c (by decide) (k2_complete c) (k2_mono _ _)
theorem k4_complete : Complete A 4 (k4 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4))) :=
  level_complete c (by decide) (k3_complete c) (k3_mono _ _ _)
theorem k5_complete : Complete A 5 (k5 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5))) :=
  level_complete c (by decide) (k4_complete c) (k4_mono _ _ _ _)
theorem k6_complete : Complete A 6 (k6 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))) :=
  level_complete c (by decide) (k5_complete c) (k5_mono _ _ _ _ _)
theorem k7_complete : Complete A 7 (k7 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))
    (Nat.pow 2 (bd 7))) :=
  level_complete c (by decide) (k6_complete c) (k6_mono _ _ _ _ _ _)

end

/-- Glue. cb are the certified envelope bounds, sb the bounds used by the search. sb may
exceed cb at r = 8 up to f8 (a known lower bound for the second largest value b) and at
r = 7 up to f7 (a known lower bound for some element of C). If no search state of the
root exists for any admissible set, the set N, b, C has a subset-sum collision. -/
theorem collision_fast {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut cb sb : ℕ → ℕ} {N : ℕ}
    (hN : N ≤ 160)
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → cb r ≤ certified st r (9-r) (cut r) N)
    (f7 f8 : ℕ)
    (hsb : ∀ r, 1 ≤ r → r ≤ 8 → sb r ≤ cb r ∨ (r = 8 ∧ sb r ≤ f8) ∨ (r = 7 ∧ sb r ≤ f7))
    (hrej : ∀ A : Finset ℕ, Ctx A N sb → ¬ St A 8 N (fcommon F0 (Nat.pow 2 N)))
    (b : ℕ) (C : Finset ℕ) (hba : b < N) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 b)
    (h8 : f8 ≤ b) (h7 : ∃ x ∈ C, f7 ≤ x) :
    ∃ S ⊆ insert N (insert b C), ∃ T ⊆ insert N (insert b C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hlt : ∀ x ∈ C, 1 ≤ x ∧ x < b := fun x hx => mem_Ico.mp (hsub hx)
  have hbC : b ∉ C := fun hx => by have := (hlt b hx).2; omega
  have hNbC : N ∉ insert b C := by
    intro hx
    rcases mem_insert.mp hx with e | hx
    · omega
    · have := (hlt N hx).2; omega
  let A := insert N (insert b C)
  have hc : A.card = 9 := by
    simp only [A,card_insert_of_notMem hNbC,card_insert_of_notMem hbC,hC]
  have hmem : N ∈ A := mem_insert_self _ _
  have hbA : b ∈ A := mem_insert_of_mem (mem_insert_self _ _)
  have hCA : C ⊆ A := fun x hx => mem_insert_of_mem (mem_insert_of_mem hx)
  obtain ⟨x0,hx0,hx0f⟩ := h7
  have hb1 : 1 ≤ b := by have := hlt x0 hx0; omega
  have h : Erdos1.IsSumDistinctSet A N := by
    refine ⟨fun x hx => ?_,?_⟩
    · rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      · have := hlt x hx
        exact mem_Icc.mpr ⟨by omega,by omega⟩
    · rintro ⟨S,hS⟩ ⟨T,hT⟩ heq
      apply Subtype.ext
      by_contra hne
      exact hno ⟨S,mem_powerset.mp hS,T,mem_powerset.mp hT,hne,heq⟩
  have split : ∀ x ∈ A, x = N ∨ x = b ∨ x ∈ C := fun x hx => by
    rcases mem_insert.mp hx with e | hx
    · exact Or.inl e
    · exact Or.inr (mem_insert.mp hx)
  have hbound : ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 →
      sb B.card ≤ B.max' hne := by
    intro B hB hne hB8
    have h0 := bound_on_subset hcut hv hcert h hc hB hne hB8
    rcases hsb B.card (card_pos.mpr hne) hB8 with h1 | ⟨hr,h1⟩ | ⟨hr,h1⟩
    · exact h1.trans h0
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; omega
      have hBC : B ⊆ C := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact e
      have := card_le_card hBC
      omega
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; have := (hlt x0 hx0).2; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; have := (hlt x0 hx0).2; omega
      by_cases hxB : x0 ∈ B
      · have := le_max' B x0 hxB; omega
      have hBC : B ⊆ C.erase x0 := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact mem_erase.mpr ⟨fun e' => hxB (e' ▸ hx),e⟩
      have := card_le_card hBC
      rw [card_erase_of_mem hx0] at this
      omega
  have c : Ctx A N sb := ⟨h,hc,hN,hbound⟩
  exact hrej A c (st_start c hmem)

/-- Slice of the search: second largest value b fixed. If the set N, b, C had distinct
subset sums, its third largest value a (the largest element of C) would be a free
candidate at the node of N and b, and the search state below it would exist. -/
theorem slice_core {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut cb sb : ℕ → ℕ} {N : ℕ}
    (hN : N ≤ 160)
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → cb r ≤ certified st r (9-r) (cut r) N)
    (f7 f8 : ℕ)
    (hsb : ∀ r, 1 ≤ r → r ≤ 8 → sb r ≤ cb r ∨ (r = 8 ∧ sb r ≤ f8) ∨ (r = 7 ∧ sb r ≤ f7))
    (b : ℕ) (C : Finset ℕ) (hba : b < N) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 b)
    (h8 : f8 ≤ b) (h7 : ∃ x ∈ C, f7 ≤ x)
    (hno : ¬ ∃ S ⊆ insert N (insert b C), ∃ T ⊆ insert N (insert b C),
      S ≠ T ∧ S.sum id = T.sum id) :
    ∃ a, Ctx (insert N (insert b C)) N sb ∧ a ∈ C ∧ (∀ x ∈ C, x ≤ a) ∧ sb 7 ≤ a ∧
      (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)).testBit (1450+a) = true ∧
      St (insert N (insert b C)) 6 a
        (fcommon (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)) (Nat.pow 2 a)) := by
  have hlt : ∀ x ∈ C, 1 ≤ x ∧ x < b := fun x hx => mem_Ico.mp (hsub hx)
  have hbC : b ∉ C := fun hx => by have := (hlt b hx).2; omega
  have hNbC : N ∉ insert b C := by
    intro hx
    rcases mem_insert.mp hx with e | hx
    · omega
    · have := (hlt N hx).2; omega
  let A := insert N (insert b C)
  have hc : A.card = 9 := by
    simp only [A,card_insert_of_notMem hNbC,card_insert_of_notMem hbC,hC]
  have hmem : N ∈ A := mem_insert_self _ _
  have hbA : b ∈ A := mem_insert_of_mem (mem_insert_self _ _)
  have hCA : C ⊆ A := fun x hx => mem_insert_of_mem (mem_insert_of_mem hx)
  obtain ⟨x0,hx0,hx0f⟩ := h7
  have hb1 : 1 ≤ b := by have := hlt x0 hx0; omega
  have h : Erdos1.IsSumDistinctSet A N := by
    refine ⟨fun x hx => ?_,?_⟩
    · rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      · have := hlt x hx
        exact mem_Icc.mpr ⟨by omega,by omega⟩
    · rintro ⟨S,hS⟩ ⟨T,hT⟩ heq
      apply Subtype.ext
      by_contra hne
      exact hno ⟨S,mem_powerset.mp hS,T,mem_powerset.mp hT,hne,heq⟩
  have split : ∀ x ∈ A, x = N ∨ x = b ∨ x ∈ C := fun x hx => by
    rcases mem_insert.mp hx with e | hx
    · exact Or.inl e
    · exact Or.inr (mem_insert.mp hx)
  have hbound : ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 →
      sb B.card ≤ B.max' hne := by
    intro B hB hne hB8
    have h0 := bound_on_subset hcut hv hcert h hc hB hne hB8
    rcases hsb B.card (card_pos.mpr hne) hB8 with h1 | ⟨hr,h1⟩ | ⟨hr,h1⟩
    · exact h1.trans h0
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; omega
      have hBC : B ⊆ C := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact e
      have := card_le_card hBC
      omega
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; have := (hlt x0 hx0).2; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; have := (hlt x0 hx0).2; omega
      by_cases hxB : x0 ∈ B
      · have := le_max' B x0 hxB; omega
      have hBC : B ⊆ C.erase x0 := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact mem_erase.mpr ⟨fun e' => hxB (e' ▸ hx),e⟩
      have := card_le_card hBC
      rw [card_erase_of_mem hx0] at this
      omega
  have c : Ctx A N sb := ⟨h,hc,hN,hbound⟩
  have hne : C.Nonempty := card_pos.mp (by omega)
  have ha := max'_mem C hne
  have hbN : b ∉ ({N} : Finset ℕ) := fun hx => by have := mem_singleton.mp hx; omega
  have hPA : insert b ({N} : Finset ℕ) ⊆ A :=
    insert_subset_iff.mpr ⟨hbA,singleton_subset_iff.mpr hmem⟩
  have hF : FreeSound (insert b ({N} : Finset ℕ)) (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)) :=
    free_insert (free_insert free_empty (notMem_empty _)) hbN
  have haP : C.max' hne ∉ insert b ({N} : Finset ℕ) := by
    intro hp
    rcases mem_insert.mp hp with e | hp
    · exact hbC (e ▸ ha)
    · have := mem_singleton.mp hp; have := (hlt _ ha).2; omega
  have hl := hbound C hCA hne (by omega)
  rw [hC] at hl
  refine ⟨C.max' hne,c,ha,fun x hx => le_max' C x hx,hl,
    free_allowed c hPA hF haP (hCA ha),
    C.erase (C.max' hne),insert (C.max' hne) (insert b {N}),?_,
    (erase_subset _ _).trans hCA,insert_subset_iff.mpr ⟨hCA ha,hPA⟩,?_,free_insert hF haP,?_⟩
  · rw [card_erase_of_mem ha,hC]
  · refine disjoint_left.mpr fun x hx hp => ?_
    have hxC := mem_of_mem_erase hx
    rcases mem_insert.mp hp with e | hp
    · exact (mem_erase.mp hx).1 e
    rcases mem_insert.mp hp with e | hp
    · exact hbC (e ▸ hxC)
    · have := mem_singleton.mp hp; have := (hlt x hxC).2; omega
  · intro x hx
    exact lt_of_le_of_ne (le_max' C x (mem_of_mem_erase hx)) (mem_erase.mp hx).1


namespace St0

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1,1 => (1,2,1217,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019702)
  | 1,2 => (1,2,1217,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019703)
  | 1,3 => (1,2,1217,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019704)
  | 1,4 => (1,2,1217,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019705)
  | 1,5 => (1,2,1217,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019706)
  | 1,6 => (1,2,1217,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019707)
  | 1,7 => (1,2,1217,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019708)
  | 1,8 => (1,2,17,0x1019f)
  | 2,1 => (1,8,89,0x40404040414040000000404040404040c040002020202020202020803000000000000000001808180000040404040404041c1000020204040404040410090202020202020202020a03)
  | 2,2 => (1,16,90,0x1010103010000000000004040808100800000000000002020203030000000000000000000000000000001010101010406040000000000404080808141400000000000002020303060000000000000000c100818000000000101010104050700000080808080808101c1e0202020202020202050a06000000000000000000c041c0000010101010101010707000040408080808080820190202020202020202020a04)
  | 2,3 => (1,32,90,0x101020100000000000000008080808000000000000000202020300000000000000000000000000000000000000001010500000000000000408140c1400000000000002020303060000000000000000010041c00000000000101010404080000000040408080818182000000000000202030604090000000000000000c100828000000000001010406040a00000000000000808100c2c000000000002020202040b00000000000000018240828000001010001010407070b00000000000080808141030000000000202030303050c0000000000000080c100c34000000000001010405040d00000000804080814181830000000000002020306040d00000000000000c0c180c34000001010101040406070c808080808081010101c282a0201020102020202050a0b000000000000000000c042c000000010101010101060a00000040808080808081c210102020202020202020a05)
  | 2,4 => (1,58,97,0x202020600000000000000000002008380000000000000000041408200000000000000002040a061200000000000000020203030a000000000000000002040105000000000000000001020082c0000000000000000040c041800000000000000000205020d000000000000000182040186800000000000004041018103800000000000000040408061e00000000000000020202030f00000000000000000000000000000000000000000041c0840000000000002040a141a0a1e0000000000020203090c05100000000000000002038501888000000000000000c14200c48000000000000020a0a0c082400000000000000030307031300000000000000000203810a0000000000000001014240c500000000000000004040c062a00000000000002020609041500000000000002038406020a00000000000041014202c1454000000000404040a0a120c2c0000000202030303070c071600000000000101820385028b800000000000410101c20145c0000000004040a0c12160c2c00000000000203050709051700000000000181830304028b8000000040410101818181c58000004040808080e1a1e102800000002020202050b0d071500000000000000000304810b0000000000000040c1c28105800000000000002040a10082e00000000000003030306041700000000000101020202028b0000000000000000410140c5c00000000000000040a0c062e00000000020203030607061600000000018182020384030a000000000000004101420105400000000000002080a10082a0000000002020205050706140000000001818182830383094040404101010141818242c3c0402020204020608080c14200001000000010102020509100000000000000000000180878000000000000000404040c34000000000002020404040a14010002000102020202020a06)
  | 2,5 => (8,89,83,0x4011e00000000000080e10063c00000000008141c2c107c0000010101838505830f800000306080b0f0f061e0000006080e101e1e0c3e0000000141418303c148000000001018385858290800000001060a0f0f05210000000000810161e084400000000008182834108c000000010284050682918000000000306080b0424000000000060c1012084800000000c1428243c148c000000000204058782120000000000006070a0325000000000000a161a064a0000000000018242c0c9800000001828384048293000030306060808080725000000008060a0c0c0a4c000000000100c101c1098000000000102860782128000000090f0f0f0f052300000000c161e1e1e0a4800000000028343c3c1094000000010406078782930000004060a0d0f0f062600000000810161e1e0a4e0000000101418303c14a00000000182848607829400000000003060b0d0429000000000020c121808520000000101020242814a0000000000103838582148000000000002080b032a0000000000010121806540000000000000182808ac00000000000005060115800000000070a0b0f042a000000000000e12180656000000000000418280cac000000000304858782150000206080c0f0f0f0728000000a1018181e1e0c520000010142430303c18a80000810304850707839500000000407080c0d052b0000004080e12141c0c5600814141c2028303c20a80181818283030487841580202030404080c0f082b00008080c12121a1a0e55010181c2428303c3c24a00000030304048606831480000020507090c0c062900004000e121216180e500001c1c24242c30301c9b83848505060787878491b04070708090c0f0f0924004060a0c0c121e1e104a00000000c18283c3c149400000000010284860213000000000000006090226000000000060a1218084a000000000000c1c240c9800000000010182848213000000000030403060425000000000060a0a0a084600000000000000014049000000000000002830112000000000000407070323000000808060a0c120c420000010141818242818780000000000028384818f80000000000040708031f000000000060a0c12083c000000c0c101c1c2018700000810102828282838d80000000000020302031d)
  | 2,6 => (45,129,91,0x1e1e1e068c000000000003c3c3c3c111c00000000078787878782a400000000f0f0f0f0f0f0649000141a1e1e1e1e1e1e109201c202c3c3c3c3c3c3c252a0283048606878787878525b05080a0c0f0f0f0f0f0a4b0060c10141a1c1e1e1e12980001818282c303c3c3c213202038485078787878785258000005090f0f0f0f0f074c00000000e121e1e1e1e0c9a00000001c3c3c3c3c3c193400000000048487878782a7000000000070f0f0f0f054e00000000e1e1e1e1e1e0c9a0000000141c3c3c3c3c193800000000048787878782a70000007090f0f0f0f0f074d000001e1e1e1e1e1e1e0e960000000003c3c3c3c3c15300000000000078787878226800000000000f0f0f0f044d00000000000001e1e1e069c00000000000003c3c3c0d3800000000000007878781a68000000000000000f0f024e00000000000001e1e1e069c0000000003c3c3c3c3c153400000787878787878783a58000008080f0f0f0f0f074c0000c0c12121e1e1e1e1098000001c1c28283c3c3c1d2c00000384878787878783a4e090f0f0f0f0f0f0f0f0a4600e141e1e1e1e1e1e1e128e0001c3c3c3c3c3c3c3c2120000000078787878787832480000000f0f0f0f0f0f06490000000001e1e1e1e1e0a94000000000003c3c3c3c112c0000000000078787878225800000000000f0f0f0f044c000000000001e1e1e1e089800000003c3c3c3c3c3c192c00000000078787878782a6000000000000f0f0f0f044d000000000001e1e1e1e089a00000000000003c3c3c0d3800000000000004078781a700000000005080f0f0f054d000000000000c121e1e089c0000000000018203c3c113800000000028284040782a6800000000060609090f054b00000000000000e0e1e0698000000000000000003c053400000000000000000780a6800000000000000000f014e0000000000000001e1e049c00000000000003c3c3c0d3400000000000000000780a7000000000000000000f014e0000000000000001e1e049a000000000003c3c3c3c112c00000000000007878781a60000000000000000f0f024c00000000000000c101e0696000000000183c3c3c3c1524000405078787878787842300000080f0f0f0f0f0f07470000000101e1e1e1e1e0c900000018183c3c3c3c3c1d2000000000040787878782a4800000006080f0f0f0f0649000000c141e1e1e1e1e0e90000001418202c2c3c3c1d240001820284848787878424801020507090c0f0f0f094800000060a0e14181e1e0e920000000080c1824282c192c00000000000002038401a68000000000000000205024f)
  | 2,7 => (169,170,20,0xf019f)
  | 3,1 => (1,16,153,0x404080400000000000000000000000000000204040604000000000000000000000000000203030304030000000000000000000000000081018181828200000000000000000000004080c101010101c10000000000000000000000406080808080a0e0a000000000000000000000303030303030507060000000000000000000000000000000203010300000000000000004040404040404040414281c000000000002020202020204040404040c180e0001010101010101010101020203030606100600000000000000000000000101818181818303c04040404040404040404080c1010101010481c0000000000000000020808080808080808120c00000000020203030303030303030303030d04)
  | 3,2 => (1,32,153,0x40408040000000000000000000000000000000404040400000000000000000000000000000203030303000000000000000000000000000101818182020000000000000000000000000000c0c10101014000000000000000000000006060608080a0c0a0000000000000000000003030303030306070600000000000000000000000000000000030083800000000000000000000000000000404140c200000000000000000000000000002040410081000000000000000000000000000000203070309000000000000000000000000000000018201050000000000000000000000000000410142410280000000000000000000000000002080a0c08160000000000000000000000000205060609050b0000000000000000000000020303030505030500000000000000000000004041018181c1c1c2c000000000000000000000204040c0e0e100e180000000000000000000202030306060809080c000000000000000000000101818181838483868000000000000000000040c0c1010101c242034000000000000000204080808080808101414180000000000000000030303030303030509090d00000000000000000000000000000202040186800000000000400000000000404041414203030000002000000000004040404040a0c12121e140001010000000000000001010203030606100b00000000000000000000000101018181818305c0000000000000000000008080c1010101048280000000000000000020406080808080808121000000000020202020303030303030303030d05)
  | 3,3 => (1,62,105,0x3010300000000000000000001818102000000000000000000410100c140000000000000000020808060c00000000000000000303060306000000000000000000000380838000000000000000000041c0820000000000000000000040c04120000000000000000000203020a0000000000000000000205010500000000000000000001024082c000000000000000000080c04180000000000000000000406020d000000000000000003038601868000000000000000414202410380000000000000000041012061e000000000000020305080c050f000000000000000182048482080000000000000000c242434104000000000000a0c14161c1e0c1e00000000000405090a0b0c061000000000000203030505068308800000000000c14181c1c34184800000000000a0c0e10181e0c24000000000303060608090f07130000000101818181838486840a00000000c0c0c0c101c243c205000000000060606060808140e2a000003010100000303080d09150000000000000003050608820a000000000000004141c2c44145400000000000004040c0c180a2c000000000000020203090f05160000000000000000018406018b8000000000000000c141c24105c00000000000002080c1a220a2c0000000000000001060a0e04170000000000000003040586020b8000000000010182024384818580000080e0c12181e1e26261228000000000408090c0c101007150000000000838404848686838b00000000810101c24242828205800000002060a0a12141216102e0000000003060609090b0c07170000000002028304850606838b0000000000c18181c1c28301c5c000000000a0a0c0e0e141a0e2e0000030305050608080b0d09168101018183038404040607060a000040c1010101c1c182030285402040808080806060c1018162a02030202000203030706090b1400000000000182020383848309000000404040c1420242c30243c00000000000002080c10100a2000000000000001020306060510000000000000808101818183078000000000008081010101018340000000406020608080808101402000001010202020201010b08)
  | 3,4 => (10,101,122,0x7011600000000000000000001c303c4410540000000000000000070a0c0e120516000000000000000101c28283044185c000000000000000606090a0d12061800000000000000c1018181c34481c64000000000000040406080c0e15071900000000000000010181c243858186800000000000000030307090d12061b000000000000000000c101c2438147000000000000000000304040b16051c00000000000000000000c0c204010740000000000000000000000070e021e0000000000000000000041c344c107800000000000000000002050b10041f00000000000000000000024343c0c7c0000000000000003080a0e151a061e000000000000000000c20245464147c00000000000000000004050f1504200000000000000000000001028400c84000000000000000000000712180321000000000000000000000143c540c8800000000000000000000000b100223000000000000000000000002c3c088c0000000000000000000000000a012400000000000000000000000004c04900000000000000000000c10181c0423000000000000000000020344c6410900000000000000000000009111403250000000000000000000343c4c501094000000000000000000000d101103260000000000000000000003c485c0c9800000000000000000d1115181d0525000000000000000242840485c601898000000000000080a0d1113151707260000000001018303440505468702494000506090b0c1112181b1c21210c230000014142430384854606c70742c900000000006090b12121616181b0925000000000001828343c505458602098000000000208090e0e12141516092600000000000082428303c505058209c00000000000002070c0c101117072800000000000001c282c384854601ca000000000000007080c0f1113170729000000000000020303040444c5c1ca400000000080a0b0d0e1115181b09280000000001420243034384c586824a4000000000306080a0b0d111519092a0000000000c1c202428404c586824a800000000000607090b0e101116082b000000000101c242c2c38404c6024ac0000040506090a0b0d101414190b2a000000c18181c1c282c303844582cac00000504060707090a0a0b0c120b2b000080c0c14141c202028344c6030aa01010204060607090e1418191e0e280000000080c10181c284850607428a40000000001020305070a121418092a000000000000408082024344c7020a800000000000000000509090f18052b000000000000000101c2030304818ac000000000000050507080c1217072a0000000000000000c14141c304818ac00000000000000000003090f12042b000000000000000000024302c3810a80000000000000003070b0e1619062800000000000000000101c2c445414a4000000000000000004070e11110529000000000000000101c3440485018a0000000000004070d10121415170826000001020343840445c606c74702c8c00000000050a0c101417171b1b09240000000000014283c404450545820940000000000040a0d0f1011151508250000000000000102428303c44481c9800000000000004070a0c0c0f0f072600000000000101c1c24303034342094000000000000000507090c0c0d062600000000000000024181828303818980000000000000004060c0b0e0f0625000000000000c18242834384044208c000000000000040709090b0d100724000000000000014181c282c343c1c900000000000020508080a0b0d100823000000008181c2020242c2c383c28840204050506060a0a0b0b0c0a070d1e000000000080c1418202824281c24800000000000000002050606070706220000000000000000004081010101490000000000000000000010001020426)
  | 3,5 => (58,150,116,0x210142000000000000000002121212104410000000000000001a212121210542000000000000017191b21212106430000000000012151619212121074400000000f11111416191b21210944000000c0c10101116171a21210a45000070a0b0d0d1015171821210b4600007090c0c0d1314161921210b460000007090a0c1112131621210a47000000006080d101113171821094700000060a0d0f1113151821210a460000000060a0d0d10111421210947000000000070b0c0d0e0e1321084800000000007090c0c0c11152108480000000000007080a0a0e121707490000000000507080a0c0f152108490000000050607090c1015212109480000000000005070a0f13212107490000000000004060b10142121074900000000002080d1113212121084800000070b0e122121212121210a460000004080b0f1221212121210a47000000007090b0e1213212121094800000000008090c0f122121210849000000007080b0d10142121210949000000000000a0c0d11212121074a00000000000070a0b0e0f2121074b0000000000000000c0c0f2121054b00000000000000000090b1221044c00000000000000000000d1221034c000000000000000000f142121044b000000000000000000d112121044c0000000000000000000002121024d0000000000000000000002121024d0000000000000000000000021014e000000000000000000000000000000000000000000000000000012014d00000000000000000000000000000000000000000000000000000000000000000000000000000000021014d0000000000000000021212121044b0000000000000000021212121044c0000000000000000000212121034d0000000000000000000002121024d0000000000000000000000021014e0000000000000000000000021014e0000000000000000021212121044d0000000000000000000212121034e0000000000000000000212121034e0000000000000000000212121034d0000000000000002121212121054b0000000000000002121212121054c0000000000000212121212121064c0000000000021212121212121074b00000002121212121212121210949f2121212121212121212121210d4600021212121212121212121210b470000000212121212121212121094800000000021212121212121210849000000000212121212121212108490000000001014212121212121084a0000000000d12212121212121084b0000000000f14212121212121084b000000000000f161821212121074c0000000000012151521212121074c000000000121316171a212121084b0000000000010141517212121074c000000000000d111416191a21074d000000000000f121518192121074d000000000000e0f1316181a21074e00000000000000f1216191d21064e000000000000f13161a212121074d000000000000e1014191f2121074e000000000000d11161b1d2121074e0000000000e12171a1c212121084d0000c1115181a1b1c212121210b4b000000c121517191a1c2121210a4c000000a0f131717191a2121210a4d000000c10151515181a2121210a4d00000000e13131415161a2121094e00000000d10111414171b2121094e000090c0e101214171b2121210b4d00000090a0e101114191b21210a4e00000000b0e0f101517181a21094e000080b0d0e141515181a21210b4d0000000090a0c11141416171a094f000000000070a0b101111151508510000000000006080b0d101012075300000000000000000080b0c0f0455000000000000000000006080a035700000000000000000000000070159)
  | 3,6 => (205,206,22,0x21019f)
  | 4,1 => (1,32,210,0x1010100000000000000000000000000000000000000000000008080808000000000000000000000000000000000000000000020203030300000000000000000000000000000000000000000000c10100c1000000000000000000000000000000000000000000002040403050000000000000000000000000000000000000000c1014141414140000000000000000000000000000000000000405050506060606000000000000000000000000000000000001414141418181c1c1c000000000000000000000000000000000505060606070707080800000000000000000000000000000141414101c1c1c1c202028200000000000000000000000000000000004040606060608090809000000000000000000000000000000000000814141c1c1c241c2800000000000000000000000000000000000306050708080a070a0000000000000000000000000000000000000101418202424182c000000000000000000000000000000000000030407090a0a060b0000000000000000000000000000000000000141c282828281828000000000000000000000000000000000101010608090b0b080b000000000000000000000000000000008080808081c24282c24300000000000000000000000000002020202020203080a0a0c0b0c00000000000000000000000000000000404080c10101c202c243400000000000000000000000000000002030303040404090c090d000000000000000000000000000000c0c10101414142430302830000000000000000000000000000000040405050606060a0a090d000000000000000000000000000000414141418181818182c2834000000000000000000000000000304050707070707070a0b0b0c0000000000000000000001014141c181c1c1c1c1c1c28282838280000000000000000000105060606060606050506060606060f0b000000000000000080c10141c1c1814141414141418141c1c442c000000000202020305060705030505050202030507060707140a0000000040c140c140800000000080000081814141818181854220402020200000000000000000202040304030304040404041905)
  | 4,2 => (1,61,170,0xc04100000000000000000000000000000000000030402050000000000000000000000000000000040c1014101800000000000000000000000000000002040506040600000000000000000000000000000000010141c0c1c000000000000000000000000000000050607080408000000000000000000000000000000014141820102400000000000000000000000000000004040609040a0000000000000000000000000000010181c202814280000000000000000000000000000040406080b050b00000000000000000000000000000001418202810300000000000000000000000000000000304080a040d000000000000000000000000000000000202c340c3400000000000000000000000000000000060a0c030e0000000000000000000000000000000000824340c3c00000000000000000000000000000003080d0e040f000000000000000000000000000000000102c380c40000000000000000000000000000003040a0d0e05100000000000000000000000000101418303c3c3c1c3c000000000000000000000000010505080d0e100710000000000000000000000000000081818303440184400000000000000000000000000030506090c0f061200000000000000000000000000014181c2c3448184800000000000000000000000000050606090911061300000000000000000000000000004181820283418500000000000000000000000000004090a0b0b130614000000000000000000000000008101c242830401c5400000000000000000000000206070a0c0c0d130815000000000000000000010182028303034445050285000000000000000000405090b0b0b0c0d0d11120b1500000000000000000081c2424283030343438382c580000000000000002030607090c0c0c0c0d0f140c16000000000000000000010181c282c2c34343c40285c000000000000000003030407080a0b0b0d0f130b17000000000000c0c140c10181c1c243434404c54385800000000000205030402030506080a0c0f0f110e17000000000140c08040810081010202c2c34404c3c5c000000000000010300030308070b0c0f0f14140d160000000080000040404142424243c40405050504050000000000000000000010104060a0c0f1010100a150000000000000000000000008141c2830383c44205800000000000000000000000005070b0b0f11120716000000000000000000000000404141c242c4044205c0000000000000000000000000007070b0c1011061700000000000000000000000181824283c40444c2058000000000000000000000000050709090b0f1207170000000000000000000000000141c24242830441c5c000000000000000000000103070709090a0c120916000000000000000000c1010181c1c242c3848482c50000000000000000000000004040407080c0e0f0815000000000000000000000000c1014142428303420540000000000000000000303050606060a0a0a0e0a140000000000000000c101014181818182828383c30480000000003040506070607070708090b0e0e0e0f0f0000000000010141414181c1c1c141c1c2828283840000000000105030501050505030306060606060f1000000080c040000080c00000000000c0c10181c443e00000000000000000000000000030405060707140d0000000000000000000000000001414101418181828000000000000000000000000020203040403030706)
  | 4,3 => (6,93,155,0x48046c0000000000000000000000000000000689010e0000000000000000000000000000c101218041c0000000000000000000000000181a20262e0a3a00000000000000000000000243034444c5418780000000000000000000004860788898a8d838f000000000000000000006070b0d0f131518081f0000000000000000a0a0c10122024262a36143e00000000000001818182434404450686c782c7800000000000000030304050687898b8c8e050f800000000000000000606080b0f13141618092000000000000000000000e0e141e22242c30104200000000000000000001c20343844505c7c20840000000000000000000404048707090b8d84110000000000000000000000708090c12171907230000000000000000000000e121a24282e3a0e4600000000000000000000000242c30485c64189000000000000000000000038485890a0b8e0392000000000000000000008090b1215191f2108230000000000000000000000e1212162e363a0e4800000000000000000000000002028505c64149400000000000000000000000004890a0e0f82928000000000000000000000000000b1214170426000000000000000000000000010162436420a4c00000000000000000000000284850708084189400000000000000000000000004890a8e0e829300000000000000000000000080c12141d21062600000000000000000000c181e26283a3e42104a0000000000000182834404c5c5c748c8c8c2c8c00000000000000038585890a0a8c0f8f8f851200000000000000000060c101114161d1e2009250000000000000000000121c20222a2e3640104c00000000000000000002c38404850607484209800000000000000000004058688090b8d8f841380000000000000000000000090e1217191b0628000000000000000000000001824282e323c0c500000000000000000000000000244850607814a400000000000000000000000385090b8d0f0314800000000000000000000071214191c1f250728000000000000000000000001224283036480c5200000000000000000000000203048505c7018a800000000000000000000038486080a0a8c83950000000000000000000000000090b101315052b000000000000000000000000010162026300a5600000000000000000000018202c485464941ca80000000000000000000000028587890b0d031580000000000000000000006090e1113161b072b0000000000000000008181c1e202c343a4a125400000000000241c2c383c4854687488989830a000000000000403860587890a8b0e0f91118614800000000000608090c0f111113191c1d1f0c2a00000000004080c161a2022262c30323a3c1a540000000000018282c2c3848484c585c646830ac00000000020384868888088909898a8b0c0695800000505070d0e0f0e1112121314141c220f2a0000000080c0c141a18241e1e2424262c3c1c56000000000142428282438384040444c5c6034ac000002838383820485868607088b0b0e100795706040202020406090b0e111216171d21241228a040000000002060e12181c1e202c2e383c245200000000000000c100028343c40585c606c2ca40000000000000000000006880b0b0c0f10839400000000000000000000f101718181c22210826000000000000000202c2c2c383a38404040144600000000000000000003c40585c6078787820900000000000000000000006880b0b0d0d0d03928000000000000000000000c0d111016161607250000000000000000000000012161e2426280c4c0000000000000000000000024303c404c5818980000000000000000000003858788098b8c039280000000000000000000005070b0d1016160726000000000000000000000000012181e202c0a4c00000000000000000000000242c3c40585c1894000000000000000000048586880b0b0b8c841180000000000000000000009090c0d1016180724000000000000000000000121212181a202c0e48000000000000000000000242424303440581c8c000000000000000000048484860606880c0410800000000000000090909090c0b0f1118170a1e000000000000000000000120c10161a22260e3e00000000000000000000000142028343c40187c0000000000000000000183038485868788040f00000000000000003040408080a0d0c0c100a1c000000000000404060c0c0c121212121812183600000000000000000080c1010181814142424740000000000000000000000000182020102028f800000000000000000000000000000000030123)
  | 4,4 => (45,132,133,0xd005240000000000000000000000062686c069200000000000000000272d3032363d06480000000001293151697199a1e9e9e852300000000848c949ca8b4b8c4f4f4f42d1c00000363e40444c5254565c64667a189000017191b1d1f252728292d3030320d4990a0b8c8c8d91121213959697181987a4800050545860788488949cacb0b8c035280000026282e303a3c44484e565a5c189600010131515181a1f21242a2b2c2d0d4b0000007888a0a8c8d8f1093139415862600002c34484c5860687c889498a4b835300001e24262c303a3e444a5056627a1a960000000001315171e1f2426272e3d0a4c00000000000000a0b8d909092951884268000000000000000647c808c9ca8b81d34000000000000000002c383c464e540c9c0000000000000000016181f24282d064e000000000000000000d0f1214961e832680000000000000000000008098a0ac11380000000000000000000003a464e54089c00000000000000000181d21242a3d064d0000000000000000e1012939e9e9e83a58000000000000000007088909cf4f41930000000000000000002c363c424e520c9a00000000000000000161a1c222528064d00000000000000000000b8c8f111202a7000000000000000000545c707c8ca019380000000000000000030363e4a7a7a0c9a0000000000000000000001a1f2428044e0000000000000000000000c8f111302270000000000000000005464788cf4f41934000000000000000303c444c7a7a7a0e9600000000000000000191e22253d3d064c0000000000000000a0c8e9013149583a600000000000000586c748898a0f4f4212c0000000262e323a444c4e527a7a7a169311417181e232325282c2c3d3d3d3d0f460000a8a8d8f8f91129414979e9e9e86a38000004c5c70747c849898acf4f4f4312000000262830383a3c42485054585c1892000001313171b1d1e202327292d2d0c490000009090a8b8e0f0f909314159586250000004040505868747c808898a8a8312c000001e22262a32383e40424a52541896000000000001217171c1e2021262a094c000000000070a0a8c0d8f0f1114140526000000004444546068687c9498a4b02d2c0000000000000282c2e3640484c5410980000000000000000015171b202227064d000000000000000090a0b8e90121483a68000000000000000000000606c7c9011380000000000000000000002e363e4a089c0000000000000000000001a1f2428044d0000000000000000000000b8d8f92022700000000000000000000005464788c1138000000000000000000000303c444a089a000000000000000151a1e2126283d074b000000000000000000c8d8f92131e832600000000000000000054606c848c9c193400000000000000000282c383e444e0c9a00000000000000000000016191b21044e0000000000000000000000b0c0e908227000000000000000000004c647080941534000000000000000000000262c3440089c0000000000000000000001215171d044e0000000000000000000088a0c8f9182a6800000000000000040546478949cf41d2c00000000000000000262c343e424e0c980000000000000000f13161a1d1e24074c000000000000006098c0e0e111314842580000000003c585c64787c98a0a8f42924018242a30363c404a4e54565c7a7a1c8c0000f1417181b1e2325272a2b30320d4700000090a8b0b8e0f911214149617062400004044484c6470788c94a0a0a8b43520000001e20242c32363e404a4c525418920000d0f111216181b1c1f252728290d495068788090b0c8c8d91121213149587a400002c3434405054586078808890983528000000014161e2426282e363a3c44169800000000000000c0f101316181a1c084e00000000000000004850788098b8c03a8000000000000000000001c2c3440581548000000000000000000000000e121806a8000000000000000000000000000090156)
  | 4,5 => (176,177,22,0x3d019f)
  | 5,1 => (1,61,185,0x2008200000000000000000000000000000000000000010140814000000000000000000000000000000000006080a0a080c0000000000000000000000000000000404060606060606000000000000000000000000000002828283038383838380000000000000000000000000000000c141c1c1c201820000000000000000000000000000000000a0a0c10120a12000000000000000000000000000000000006070909040a00000000000000000000000000000003038404850503050000000000000000000000000000000001c1c242c2c142c000000000000000000000000000000000c0e1012180a1800000000000000000000000000000000000808090a040d00000000000000000000000000000000030304868682868000000000000000000000000000000001c20203438143800000000000000000000000000000000001210161a081e00000000000000000000000000000007080a0a0d0e060f0000000000000000000000000000000184048506870308000000000000000000000000000000c24283034383c1c400000000000000000000000000e121a1a1c1c1c1e1e121e000000000000000000000000000a0a0d0e0e0e0f10081000000000000000000000000000038485870707078804088000000000000000000000000001c0c242c34383840204800000000000000000000000000040814141a1e202410240000000000000000000000000001030407090d0f120813000000000000000000000000000000038486868709830a0000000000000000000000000001c24242c3840445020500000000000000000000000000e1212141c1a202226122a000000000000000000000000080b0a0d0d0f12141409150000000000000000000203058686868789098a0a0a060a000000000000000000000142034383840404c5454542c5400000000000000000004040c16161c202222282a2a182c0000000000000000020303090c0d0f1112121414150d1600000000000000000001820204858687880909090a060b8000000000000000c0c101414242830343c3c4c4c54385c0000000000000608080a0a0a14181c1e2426282c2c1e2c000000000000010204060606060a0d0d0f101213140f17000000000001010303830302830585060707080a8a080b800000000181c1c18141418182c2c383838485050504458000e0e100c0c06060c0c0e181620202022262828282828000708030303020202010407080c0c10111112131514150004000202018101008101010284848688090989098a0b0000000000c0000000004080c10182038444844485444580000000000000000000000000a0c101a1c1c222026122e000000000000000000000003040509090d0e0e12130a1700000000000000000000018283838505050789098b058b00000000000000000000004141814181c2c2c3c484c2c5c00000000000000000000060c0808081016181e2026162e0000000000000000000202000102040b0c0c1012140c16000000000000000000000081828286068808888a0a058a000000000000000000000000c1010142430303c40442854000000000000000000000606060c10121418181822162a00000000000000000003040407090b0c0d0d0d11120c140000000000000001818405050586068686868808080709000000008182424282c2c2c302c2c30302c34343838483c0000000612121212141414141212121212121214142420000105060a0a0a0a0a0b0a0a0a0a0a0a0a0a0a0a0a14108101010204038484038404038383840404850505050b0780004001808040c080c080810141c20282428282828503400000000000000000000040204060a0c10100e100e16140000000000000000020202030303030203040405050d06)
  | 5,2 => (4,91,170,0x171b021c00000000000000000000000000000000054646c0c740000000000000000000000000000001415181b041e0000000000000000000000000003848505c6c741878000000000000000000000000080e1015171a1c071f0000000000000000000001c2430404c58607070247c000000000000000608090a0f1015181a1c1d1d0c1e0000000000000001c18282c2c2c485c606c787c307c000000000000000707080b0c0c111517181a1e0c2000000000000000020201c2c30303450605c64703084000000000000000007080b090b12141617181e0b21000000000000000002020303028385860585c682c88000000000000000000090808090c11141515180a2300000000000000000002024242c384c5054606c288c0000000000000000000009090a0c1012131718092400000000000000000000000282430404054646c2090000000000000000000000a0a0c0d151818202209230000000000000000000000000283848546064741c900000000000000000000000000c0c0e14151822072500000000000000000000000002c344c545c64801c94000000000000000000000000000b101516171d062600000000000000000000000000038445458646c189800000000000000000000000c0e1314181c1c22082500000000000000000000000003c3c48646c6c7c1c9800000000000000000000000c101316191b1c20082600000000000000000000040444c60646c7c80882494000000000000000c0f1216181f1f1f202022230c230000000000000002c383c506c6c7c7c808080883090000000000000000d0c0d1212141b1f1f1f21220c250000000000000000020443c444c586c707c7c802c98000000000000000d0e0e11121217181b1b1f220c260000000000000002434343c484c484c5c686c88309c000000000000000009090c10111013141415220b28000000000000000001c24343830484c4c5468882ca0000000000000000004060d0d0e0d10111316220b290000000000000000000141c2028303c4450608828a4000000000000000c0d0e070b0d1011172224280c280000000000000002c343838283038405078889430a4000000000000000000000007090d0f12191d22082a0000000000000000000000000344c44505874941ca80000000000000000000000080b0d0f11141a22082b00000000000000000000000202c3840545c688020ac00000000000000000000080e0f1214171d2128092a0000000000000000000000030344054586c7c9420ac00000000000000000000090a0f1213181c1e23092b00000000000000000002834404c64647084909428a8000000000000080b0f1619191b1e21222528280d28000000000000028284c584c586468787c8c8c9434a400000000000000061115171716181b1e2020200c2a00000000000001038485c60606470788084849834a80000000000000b0d10131717191d1d1f2021220d2b000000000003434384c5858647474787c7c849038ac0000080a0c0e0e1115161a1a1e1e1e20212425112a0001c2424242c3440404c5c5c686c7c7c80808448ac00060708090b0d0c0f131616181c1c1c1c2023122b0001c20241c30383c4c5054586068686c7c848848a807070c0d0d11101012131718181a1c1e21252613280001c2c2434382c3034384c545860646c74848448a40005060a0908080a0b0c1213141818191c1d2112298000c140c181c2424243448505460646474848450a000020400000009091213141516191c1d2121211226000000000282c484c50585864707074848484883c8c0000000000000b0b0d13141616181a1c1c1d1d0d2400000000000000028282838444c505860606868309400000000000000000b0b0d0e10141517181a1f0b250000000000000000010102830384c5050585c6c2c98000000000000000000050a0c0f1013141516190a2600000000000000010282c2c303c404850606c7c309400000000000000000708090c0d0e0f1214151b0b260000000000000000010102028343c3c484c606c2c9800000000000000000304090d0e1010141518190b25000000000000000142c34383c484c5060606470308c0000000000000000070909090c0c12141518190b2400000000000000000000000141c28484c505460209000000000000000000000000008091213141616072300000000000000000000000242c484c505858642084000000000000000007090c0c131416161619190b1e0000000000000000000001c1c2c3440404c5858247c000000000000000000000407080c0d0f101113091f0000000000000000000000820242838383c4050247800000000000000000606090a0b0b0c101114160b1c0000000000000041c242c2c3030304044484c503468000000000000000003080a0a0b0c0c0d0c0c0d0b1c000000000000000000008142424282c2c2028282878000000000000000000000003090909090706060820000000000000000000000000000041418280c14188c000000000000000000000000000000000102010326)
  | 5,3 => (44,130,118,0xf901040d2000000000000383b3e3f41414207460000000000ccccdcececfcfd00211c00000002a2e2f3337383b3c3c0948000000a4acacacc4d0d4e4f0f02924027282a2b2b2f323436393c400c4988909ca4a8a8b0c4d0d0d8e4ec3528020242829292b3033343435390c4b7484a0a4a4a8b4ccd0d0d4e0f0352c000252627272b2e31323436370b4c0000889494a0a4b0c0c4d0d4e02d31f21212527272c2c323435373b0d4b007474889090a0a0b0c8ccd0e03130018181d2222252528313233370c4d54546878788c9094b0bcbccce0353400000001c1d2123262b2c3033094e0000000000007c8c98a8b8c0c81d380000000000021262a2c2e3739074d00000000000000849ca4acc8d01938000000000001e2124292f3134074e0000000000000090a4b0c0e4e8193400000000000272a3435363b3b074b0000000000000098c0c8c8d8d819300000000000000212a2f2f3333064d0000000000000000a8b0c4c4d0153400000000000000000292d2d30044e000000000000000094a4a4b8d41538000000000000023242c2f3236064d00000000000000848498b0b8c41938000000000002020222b2c2f37074e0000000000000090a0b0c0d4dc193400000000000262d303439393a074b000000000000009cacc0d4d4d819300000000000022252c34343537074c00000000000094b4c4c4d0d8d81d2c0000000262c2e3133333637370949889ca4b4c0ccd0d0d0dce0e4e43518023282a2d2f333434343535350c4700849498a4b0bcccd0d0d0d4d43120021232426292b3031343535350c4900009090a0a8b4bcc4c8c8d0d82d2400000232629292c2e2f2f31340a4a0000008894a8a8a8a8b4b4b8c8292c00000222627272a2a2a2a2f320a4b000000808c949498a0acacb8c429300001e2022222325272a2c30300b4c007c7c7c808c90a4acb8c0c4cc312c01f1f2020202125282b2e2f330c4c007c7c7c80808084949ca8b0c43135b1b1c1d2020202124272b2d320d4d0000000074747884848c98a0b82538000000000001e1e202323272f074e000000000000747c8080a0bcc81d3400000000000001e1f1f24292d064e000000000000686c6c80909cb81d3800000000000001d1f24282c30064d0000000000007494a0a4c8d0d01d2c00000000000002326282e3333064c00000000000000788894a0c0c419340000000000000001f262b2b2f054d000000000000000000909c9cac1138000000000000000202323282a054e0000000000000084849494a8cc193400000000000001e1e2222242e064e0000000000006464787c80a8b41d3800000000000001a1b24282b30064d000000000000808c94acc0ccd81d2c00000000000002022292b2d33064c0000000000006c7498a0a8b8cc1d30000000000002224262a2e3135074b000000008490a0a4b8c4ccdce02525c212525282f303136363a3f3f0d46007484888cb0bcbcc8c8dcf0f0311c01c202122282c2c30303237370c4864747c8088a0a0b4b4bcccccd435200001c1f202324282b2c2f2f320b490000747880888c98a4b4b4b8bc2d2581c1f202021272a2b2b2c33370d48006c7c80808490a4acacb0c0d0312591b1e202023282a2a2b2d30320d490050606c78808894a4a4a8b0b4312c0000018181b1f20232929292b0a4d000000006060647074849498a8253c00000000014151519191d21210851000000000000484c4c545864701d4c00000000000000000001314160355)
  | 5,4 => (173,174,23,0x54019f)
  | 6,1 => (5,94,205,0x1a011a00000000000000000000000000000000000000000000d0d810d8000000000000000000000000000000000000000006c6c6c0c70000000000000000000000000000000000000034363638380a38000000000000000000000000000000000001a1a1a1a1c1d061d0000000000000000000000000000000000d8d8d8d8d8d8e838f000000000000000000000000000000646c707070707070782478000000000000000000000000000323434383838383a3a3a143e0000000000000000000000015181a1b1b1d1d1d1d1e1e1e0c1f000000000000000000b0b0b0c8d8e0e0e8e8f0f0f0f0f0f078f000000000000000000585c5c5c6870707070787c7c7c7c7c3c7c000000000000000002e2e303030363a3a3a3a3e404040401e40000000000000000000018181919191c1d1d1e1e202020200e21000000000000000000c0c8c8d0d0d0e0e0f0f8f9090909087908000000000000000000064686868686868747c80808484883888000000000000000000030343636363636363c40404040441c460000000000000000019191b1c1c1c1c1c1c1f21212121230f23000000000000000000000000e0e0e0e0e8e8e90109091110612000000000000000000000000007474747878788080888c8c2c90000000000000000000000003a3c3c3c3c3c3c42464646461846000000000000000000000001c1e1f1f1f1f1f1f222424240c240000000000000000000000000000f90101010101011921205128000000000000000000000000000808080808484848c8c9428940000000000000000000000000003e424242424242424248144c000000000000000000000000000202121222222222222250a26000000000000000000000001010101111919191919192928612800000000000000000000000848484848c8c8c8c8c8c8c8c309800000000000000000000000004244444848484848484848164c000000000000000000000002223232424242424242424240c250000000000000000010919191919191919191919191919187918000000000000000002c88909090909090909090909090903c900000000000000000018404648484a4a4a4a4a4a4a4a4a4a1e4a000000000000000000021212323252525252525252525250e2600000000000000000058586870a8e0e8e8f0f13131313130793000000000000000000003030383c646c747878789898989c389c000000000000000000018181a1e2a30343a3e3e3e4a4a4e1c50000000000000000000b0b0d0d0f14161b1e1e1f1f1f26270f2800000000000000000000000050707080c0e0e0f0f0f1092861480000000000000000000000000283050646470707084889c2ca40000000000000000000000016161a2a32343440444a505018500000000000000000000000009090b0d1517171e222226260c2900000000000000000000000000006060789898e11119191851500000000000000000000000000003034343c64808c8c90a028a800000000000000000000000000016161a1c2a384444484a14560000000000000000000000000000c0c0e0f191d232325280a2b00000000000000000000000060606878c0e10909293939506150000000000000000000000002c2c343850647884989898a030ac00000000000000000000000001c1c1e323e44464c4e4e501656000000000000000000000000f0f1a2021232627272829290c2a0000000000000000007880d8f8f90919293941414141414079400000000000000000040788470888c8890989ca4a4a4a4a43ca4000000000000000002c363e4242464646464e52525252521e5400000000000001010171c1f1f222424242427272828282a112a00000000000000888888c0e0e1011921212121213131314889580000000000000004844606074848c8c8c8c8c8c8c8c9ca840ac0000000000000222424323c42424448484848484850545422540000000000000101312131a1e1e22232424242425252828112b00000000000000009898a0d0d0f91111191919292929294881580000000000000505050506c7c7c8484849094989898a4a444a80000000282a282a2a36363c3c3c444a4c4c4c4c4c50505028500000000151413151515151a1a1a1f23252525252525252514290000000098a0a0a0a000a0a0a0d901191919292931313130a1480004850500000000000005470808084909094989898989858a260000000000000000003838424044464a4a4a4a4a4a4a4a304c0000000000000161d1f2120232323232323232323232323112300000000000000b8b8e8e90101011121212121212121212089200000000000000000000587070707c888c9090909090909038940000000000000000028282c2c343e42444646464646464a1e4a0000000000000000000020213171b1d20202021212119190e26000000000000000000080858b898b0d0e0e0f0f090c8c928793000000000000000404040404505058586838384c64646464449400000000000000404040404242428281216161e1e1e1e22224c0000000000000000002020203120407090a0a0a0a0a0e100f26000000000000000000181818203840404040404040505080792800000000000000810101010101014181818181c28444450448c000000000000002060606060606060606080a0a0e16161c224800000000000000000000001010101010101040507080a0b0d240000000000000000000000000008080810283030303840785918000000000000000000000000808080c0c10141424404848308400000000000000002020202020204080a141822262a2a32203c00000000000000000000101010101020506080b111314160e1f000000000000000000001010101010101828388890a0a0b070f80000000000000000000000808080c0c182c484c5450505034780000000000000000000060606080e262628262a2a282a2a1c38000000000000000000000020404040d0d14130f0b1214140d1d00000000000000000000000008181828484870483038607060f800000000000000000000000000000081018182810101020248400000000000000000000000000000000004080a0a0808040e46000000000000000000000000000000000000203030303030625)
  | 6,2 => (47,133,134,0x115151c0d200000000000000000000004444444604490000000000000000010105111515141924000000000003e3f4144454546464609480000e4f4f4fd050d15191919191918351802f353a3a3e4040424547474747470e47bcbcbcd8d8fcfcfd050d19191d1d1c3d2002f2f30303c3f40404044444646460e49b8b8c0c4e0fd0101050505111111243d2402f2f31323c3e40414141414141480e4a00bcbcc0c8e0ecf501090909090918392ee2e30303237393e4141424242434a0f4b00000000c4c4ccecfcfd05050511202d3000000000000373c3c3f3f3f44454a094c000000000000e0f0f0f10d15212d2c252c00000000000003838384145454949084c00000000000000c8c8c8f9151919182134000000000000000003a434646474b064d000000000000000000000115151d2011380000000000000000000004646484b044e000000000000000001111119212930193400000000000000000000045474749044e000000000000000000000119192128113800000000000000000464647474b4b064d0000000000000115151921212d2d2c212c00000000000004343434648484848084c00000000000001091111111d25252421340000000000000000045454849494a064d00000000000000000000011921212811380000000000000000000004646494a044e0000000000000000010d0d1d25252c19340000000000000000000004647474a044e00000000000000000000011919192411380000000000000000044444447474a064d000000000000011515151521212928212c00000000000004445464646464848084c000000000001010919191919191918253000000000000444547474747474747094b000000010915191d1d1d1d1d1d1d1c2d27e41434545464646464646464646460f4600ecfd0505111d1d1d1d1d1d1d1d1c391c039393b3b414545474747474747470e4800dcdce4e4f5090915151519191918392402525252526262629292e323234340e4900909090909090909898a8c0c0c8c839280242424242424242424272a2a2c300e4b949494949494949494949898a0a8b43d2c000000024242424242424242526290b4c00000000000090909090909090989c25300000000000025252525252525292b094b000000000000008c8c94949494989c213000000000000002121232326262626084d0000000000000000008490909c9c9c193400000000000000000000022252525044e000000000000000000000084909094113800000000000000000202222242828064d000000000000000000000084889494113800000000000000000000021232325044e0000000000000000008488888c9898193400000000000002222222427272729084b000000000000008c8c8c8c94a0a0a0213000000000000002020202323252626084d000000000000000000808090909494193400000000000000000000021232525044e0000000000000000000000889090981138000000000000000001f2123252727064d0000000000000000000000808c9494113800000000000000000000023242626044e00000000000000000080909494a0c419340000000000000252525262d393939084b0000000000000088889898a8cccccc21300000000000020202326282f2f2f33094c00000000000084989cb0b0b0bcbcd0252c000000023272a2a2a2c2c30383a3a0b4984a0a4a4a4a8a8b4c8d0e4ececf4f43d1802529292929292b2e3033393b3c3c0e47008ca8a8a8a8a8a8acb4bce4e8f0f0392222727272a2a2a2b2b2c333a3b3d3d0f48009494949c9cacacacb0bcececf0f03926424242525282a2c2c2c35353c3c3c0f4900909090909098a4acacb4c4c4d8f0392c00025252525252526282a2c2e2e320d4d00000000000094949498989ca8b0b4253c00000000000000000262626272a2b06510000000000000000000000949c9c9c114c000000000000000000000002426260355)
  | 6,3 => (179,180,23,0x6b019f)
  | 7,1 => (49,137,167,0x8e0290000000000000000000000000000000011919200d2000000000000000000000000000000222222238224800000000000000000000000004545454545480649000000000000000000008a8c8c8c8c8c8c909012900000000000000000011111191919191919191829240000000000000222222a2a3a3a3a3a3a3a3a38624800000004143434546464747474747474747470f4882828282888c8c8c8c8c8c8c8c8c8c8c8c8c8c268d0109090909151d1d1d1d1d1d1d1d1d1d1d1d1c4d1c000000021a1a323a3a424242424242424242407a4000000000000004646484848484848484848480c4900000000000000008e929292929292929292921692000000000000000001212525252525252525282928000000000000000002324242424242424242505258000000000000000000000494949494949494b084b000000000000000000000000009292929294940c9800000000000000000000000001212121292d2c193000000000000000000000023232324a5a5a5a584258000000000000000000000000047474a4c4c4c064c000000000000000000000000000090909698980a9a000000000000000000000000012125252d2d34193400000000000000000000000000024a4a4a4a602a700000000000000000000000000484a4a4a4a4d064e00000000000000000000008c92949496969a9a109a0000000000000000000000000001252d2d2d2c15380000000000000000000000000000026262626022700000000000000000000000000004c4c4c4c4c054d000000000000000000000096969696969696961096000000000000000000000000013131313131301930000000000000000000000000000262626262602a6800000000000000000000000004a4a4b4b4b4d064d00000000000000000000000000008e929292980a9c00000000000000000000000001191919192934193800000000000000000000023a3a3a3a3a5a6a6842680000000000000000000000000484848484b4b064e000000000000000000000000009090909090980c9c0000000000000000000001252525252525313021340000000000000000024a4a4a4a4a4a4a5a5a58525800000000000000000484848484848484848480a4c00000000000000009292929292929292929292169800000000000001252525252525252525252524312c000000024242424242424242424242424242407a4c6464646464646464646464646464646464646134678787878787878787878787878787878787878268e00000000e8e8e8e8e8e8e8e8e8e8e8e8e8e8e83d2000000000000001c9c9c9c9c9c9c9c9c9c9c9c8624800000000000000039393939393939393939390b49000000000000000000747474747474747474741494000000000000000000dcdcdce4e4e4e4e4e4e4292c0000000000000000000001b1b1c9c9c9c9c9c842580000000000000000000000000363a3a3a3a3a064c000000000000000000000000006e6e747474740c980000000000000000000000d4d4dcececececec212c00000000000000000000000001a9c1e1e1e1e03260000000000000000000000000000363939393b054d000000000000000000000000006a6e6e6e70700c9a0000000000000000000000000000d8d8d8d8d8153800000000000000000000000001b1b1b1b1b1b032700000000000000000000003737373737373737084d00000000000000000000000000006c6c6c6c6c0a9c000000000000000000000000000000d8d8d8d811380000000000000000000000000001b9b9b9b9c82a68000000000000000000000353537373838393c084b000000000000000000000000006a70707070740c980000000000000000000000000000d8e4e4e4e4153400000000000000000000000001a9b9b9c9c9d032680000000000000000000000000003636373a3a054e000000000000000000000000006c6c6c7076760c9c0000000000000000000000dcdcdcdce4f0f0f0213400000000000000000000000001b9b9c1d1d1d032700000000000000000000000000383839393939064e00000000000000000000006e72727272727272109a000000000000000000e0e8e8e8e8e8e8e8e8f0292c000000000000000001c1c9c9c9c9c9c9c9c9d05260000000000000000393939393939393939393b0b4c00000000000000747474747474747474747878189600000000e8e8e8e8e8e8e8e8e8e8ececf0fcfc3d25d9d9d9d9d9d9d9d9d9d9d9d9d9ea02020202109a33c3c3c3c3c3c3c3c3c3c3c3c3c3c3e4141414113470000000076767676767676767678787a7e7e821e9200000000000000ececececececececf4f4f8f8312c000000000000000001e1e1e1e1e1e1e1e1f1f0526800000000000000000003a3a3c3c3c3c3c3c3d094f00000000000000000000000000747a7a7a7a7a0ca2000000000000000000000000000000ecf8f8f8114c00000000000000000000000000000001d1e1e01aa8000000000000000000000000000000000003b0157)
  | 7,2 => (185,186,24,0x82019f)
  | 8,1 => (178,179,24,0x8f019f)
  | _,_ => (0,0,0,0)

set_option maxHeartbeats 0 in
theorem verified (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : verifiedLayers stages r = true := by
  interval_cases r <;> refine verifiedLayers_intro _ _ fun k hk => ?_ <;> interval_cases k
  exacts [verifyStage_of_rows (every_append 1 (every_append 1 (every_zero _))),
    verifyStage_of_rows (every_append 1 (every_append 1 (every_zero _))),
    verifyStage_of_rows (every_append 1 (every_append 1 (every_zero _))),
    verifyStage_of_rows (every_append 1 (every_append 1 (every_zero _))),
    verifyStage_of_rows (every_append 1 (every_append 1 (every_zero _))),
    verifyStage_of_rows (every_append 1 (every_append 1 (every_zero _))),
    verifyStage_of_rows (every_append 1 (every_append 1 (every_zero _))),
    verifyStage_of_rows (every_append 2 (every_zero _)),
    verifyStage_of_rows (every_append 8 (every_zero _)),
    verifyStage_of_rows (every_append 16 (every_zero _)),
    verifyStage_of_rows (every_append 32 (every_zero _)),
    verifyStage_of_rows (every_append 58 (every_zero _)),
    verifyStage_of_rows (every_append 28 (every_append 61 (every_zero _))),
    verifyStage_of_rows (every_append 8 (every_append 12 (every_append 27 (every_append 82 (every_zero _))))),
    verifyStage_of_rows (every_append 170 (every_zero _)),
    rfl,
    verifyStage_of_rows (every_append 16 (every_zero _)),
    verifyStage_of_rows (every_append 32 (every_zero _)),
    verifyStage_of_rows (every_append 62 (every_zero _)),
    verifyStage_of_rows (every_append 12 (every_append 34 (every_append 11 (every_append 44 (every_zero _))))),
    verifyStage_of_rows (every_append 8 (every_append 6 (every_append 10 (every_append 31 (every_append 16 (every_append 12 (every_append 67 (every_zero _)))))))),
    verifyStage_of_rows (every_append 206 (every_zero _)),
    rfl,
    rfl,
    verifyStage_of_rows (every_append 32 (every_zero _)),
    verifyStage_of_rows (every_append 35 (every_append 26 (every_zero _))),
    verifyStage_of_rows (every_append 14 (every_append 22 (every_append 17 (every_append 6 (every_append 34 (every_zero _)))))),
    verifyStage_of_rows (every_append 5 (every_append 4 (every_append 4 (every_append 7 (every_append 19 (every_append 9 (every_append 24 (every_append 8 (every_append 52 (every_zero _)))))))))),
    verifyStage_of_rows (every_append 177 (every_zero _)),
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 21 (every_append 14 (every_append 6 (every_append 20 (every_zero _))))),
    verifyStage_of_rows (every_append 13 (every_append 15 (every_append 9 (every_append 12 (every_append 5 (every_append 4 (every_append 7 (every_append 26 (every_zero _))))))))),
    verifyStage_of_rows (every_append 1 (every_append 7 (every_append 4 (every_append 5 (every_append 19 (every_append 10 (every_append 9 (every_append 19 (every_append 7 (every_append 49 (every_zero _))))))))))),
    verifyStage_of_rows (every_append 174 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 12 (every_append 5 (every_append 7 (every_append 8 (every_append 6 (every_append 9 (every_append 6 (every_append 4 (every_append 4 (every_append 6 (every_append 8 (every_append 19 (every_zero _))))))))))))),
    verifyStage_of_rows (every_append 6 (every_append 3 (every_append 3 (every_append 6 (every_append 19 (every_append 8 (every_append 14 (every_append 17 (every_append 5 (every_append 52 (every_zero _))))))))))),
    verifyStage_of_rows (every_append 180 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 6 (every_append 3 (every_append 3 (every_append 10 (every_append 17 (every_append 6 (every_append 13 (every_append 18 (every_append 5 (every_append 56 (every_zero _))))))))))),
    verifyStage_of_rows (every_append 186 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 179 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    rfl]

end St0

namespace N159

def cut : ℕ → ℕ
  | 1 => 1 | 2 => 169 | 3 => 205 | 4 => 176 | 5 => 173 | 6 => 179 | 7 => 185 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 1 | 2 => 15 | 3 => 33 | 4 => 61 | 5 => 84 | 6 => 107 | 7 => 130 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St0.stages r (9-r) (cut r) 159 := by
  interval_cases r <;> decide +kernel

theorem sb_ok (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 8) :
    cb r ≤ cb r ∨ (r = 8 ∧ cb r ≤ 143) ∨ (r = 7 ∧ cb r ≤ 128) := Or.inl (le_refl _)

/-- Every next element `a` in `[lo,hi)` is excluded. -/
def Cov (A : Finset ℕ) (j F lo hi : ℕ) : Prop :=
  ∀ a, lo ≤ a → a < hi → F.testBit (1450+a) = true → St A j a (fcommon F (Nat.pow 2 a)) → False

theorem cj {A : Finset ℕ} {j F l m h : ℕ} (x : Cov A j F l m) (y : Cov A j F m h) : Cov A j F l h :=
  fun a h1 h2 => (Nat.lt_or_ge a m).elim (x a h1) fun g => y a g h2

theorem cp {A : Finset ℕ} {j F p : ℕ} (h : ¬ St A j p (fcommon F (Nat.pow 2 p))) : Cov A j F p (p+1) :=
  fun a h1 h2 _ hst => h ((by omega : a = p) ▸ hst)

theorem nd {A : Finset ℕ} (c : Ctx A 159 cb) {j hi F : ℕ} (x : Cov A j F (cb (j+1)) hi)
    (hj : j+1 ≤ 8 := by decide) : ¬ St A (j+1) hi F :=
  fun h => let ⟨a,h1,h2,hf,hst⟩ := st_step c hj h; x a h1 h2 hf hst

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 1)

theorem comp1 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 1 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 1 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 1) (Nat.pow 2 15)

theorem comp2 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 15 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 1) (Nat.pow 2 15) (Nat.pow 2 33)

theorem comp3 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 15 from rfl, show cb 3 = 33 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 1) (Nat.pow 2 15) (Nat.pow 2 33) (Nat.pow 2 61)

theorem comp4 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 15 from rfl, show cb 3 = 33 from rfl, show cb 4 = 61 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 1) (Nat.pow 2 15) (Nat.pow 2 33) (Nat.pow 2 61) (Nat.pow 2 84)

theorem comp5 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 15 from rfl, show cb 3 = 33 from rfl, show cb 4 = 61 from rfl, show cb 5 = 84 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 1) (Nat.pow 2 15) (Nat.pow 2 33) (Nat.pow 2 61) (Nat.pow 2 84) (Nat.pow 2 107)

theorem comp6 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 15 from rfl, show cb 3 = 33 from rfl, show cb 4 = 61 from rfl, show cb 5 = 84 from rfl, show cb 6 = 107 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 6 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K7 : ℕ → ℕ → Bool → Bool := k7 (Nat.pow 2 1) (Nat.pow 2 15) (Nat.pow 2 33) (Nat.pow 2 61) (Nat.pow 2 84) (Nat.pow 2 107) (Nat.pow 2 130)

theorem comp7 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 7 K7 := by
  have h := k7_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 15 from rfl, show cb 3 = 33 from rfl, show cb 4 = 61 from rfl, show cb 5 = 84 from rfl, show cb 6 = 107 from rfl, show cb 7 = 130 from rfl] at h
  exact h

theorem R7 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K7 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 7 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp7 c) (k7_mono _ _ _ _ _ _ _) h1 h2 hf hst false))

set_option maxHeartbeats 0 in
def b146_130 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 130 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 130))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 114) (cj (R5 c 114 116) (cj (R5 c 116 119) (cj (R5 c 119 121) (cj (R5 c 121 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (R5 c 129 130)))))))))))))⟩

set_option maxHeartbeats 0 in
def b146_131 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 131 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 131))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 114) (cj (R5 c 114 116) (cj (R5 c 116 117) (cj (R5 c 117 120) (cj (R5 c 120 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (R5 c 130 131)))))))))))))))⟩

set_option maxHeartbeats 0 in
def b146_132 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 132 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 132))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (R5 c 131 132))))))))))))))))⟩

def b146_133_122 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 122 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 133)) (Nat.pow 2 122))) :=
  ⟨nd c (cj (R4 c 84 121) (R4 c 121 122))⟩

def b146_133_124 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 124 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 133)) (Nat.pow 2 124))) :=
  ⟨nd c (cj (R4 c 84 121) (R4 c 121 124))⟩

def b146_133_125 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 125 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 133)) (Nat.pow 2 125))) :=
  ⟨nd c (cj (R4 c 84 121) (R4 c 121 125))⟩

def b146_133_126 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 126 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 133)) (Nat.pow 2 126))) :=
  ⟨nd c (cj (R4 c 84 125) (R4 c 125 126))⟩

def b146_133_127 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 127 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 133)) (Nat.pow 2 127))) :=
  ⟨nd c (cj (R4 c 84 125) (R4 c 125 127))⟩

def b146_133_128 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 128 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 133)) (Nat.pow 2 128))) :=
  ⟨nd c (cj (R4 c 84 121) (R4 c 121 128))⟩

def b146_133_129 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 129 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 133)) (Nat.pow 2 129))) :=
  ⟨nd c (cj (R4 c 84 122) (R4 c 122 129))⟩

def b146_133_130 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 130 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 133)) (Nat.pow 2 130))) :=
  ⟨nd c (cj (R4 c 84 125) (R4 c 125 130))⟩

def b146_133_131 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 131 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 133)) (Nat.pow 2 131))) :=
  ⟨nd c (cj (R4 c 84 122) (R4 c 122 131))⟩

def b146_133_132 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 132 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 133)) (Nat.pow 2 132))) :=
  ⟨nd c (cj (R4 c 84 122) (R4 c 122 132))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_133 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 133 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 133))) :=
  ⟨nd c (cj (R5 c 107 108) (cj (R5 c 108 110) (cj (R5 c 110 111) (cj (R5 c 111 112) (cj (R5 c 112 113) (cj (R5 c 113 114) (cj (R5 c 114 115) (cj (R5 c 115 116) (cj (R5 c 116 117) (cj (R5 c 117 118) (cj (R5 c 118 119) (cj (R5 c 119 121) (cj (R5 c 121 122) (cj (cp (b146_133_122 c).out) (cj (R5 c 123 124) (cj (cp (b146_133_124 c).out) (cj (cp (b146_133_125 c).out) (cj (cp (b146_133_126 c).out) (cj (cp (b146_133_127 c).out) (cj (cp (b146_133_128 c).out) (cj (cp (b146_133_129 c).out) (cj (cp (b146_133_130 c).out) (cj (cp (b146_133_131 c).out) (cp (b146_133_132 c).out))))))))))))))))))))))))⟩

def b146_134_133 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 134)) (Nat.pow 2 133))) :=
  ⟨nd c (cj (R4 c 84 119) (R4 c 119 133))⟩

set_option maxHeartbeats 0 in
def b146_134 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 134 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R5 c 107 110) (cj (R5 c 110 113) (cj (R5 c 113 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cp (b146_134_133 c).out))))))))))))))))))⟩

def b146_135_133 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 135)) (Nat.pow 2 133))) :=
  ⟨nd c (cj (R4 c 84 124) (R4 c 124 133))⟩

def b146_135_134 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 135)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 134))⟩

set_option maxHeartbeats 0 in
def b146_135 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 135 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 135))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (cp (b146_135_133 c).out) (cp (b146_135_134 c).out))))))))))))))))))⟩

def b146_136_126 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 126 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 136)) (Nat.pow 2 126))) :=
  ⟨nd c (cj (R4 c 84 125) (R4 c 125 126))⟩

def b146_136_133 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 136)) (Nat.pow 2 133))) :=
  ⟨nd c (cj (R4 c 84 122) (R4 c 122 133))⟩

set_option maxHeartbeats 0 in
def b146_136 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 136 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 113) (cj (R5 c 113 115) (cj (R5 c 115 117) (cj (R5 c 117 119) (cj (R5 c 119 121) (cj (R5 c 121 122) (cj (R5 c 122 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (cp (b146_136_126 c).out) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (cp (b146_136_133 c).out) (cj (R5 c 134 135) (R5 c 135 136))))))))))))))))))))⟩

def b146_137_128 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 128 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 137)) (Nat.pow 2 128))) :=
  ⟨nd c (cj (R4 c 84 125) (R4 c 125 128))⟩

def b146_137_133 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 137)) (Nat.pow 2 133))) :=
  ⟨nd c (cj (R4 c 84 118) (R4 c 118 133))⟩

def b146_137_135 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 137)) (Nat.pow 2 135))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 135))⟩

def b146_137_136 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 137)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 84 135) (R4 c 135 136))⟩

set_option maxHeartbeats 0 in
def b146_137 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 122) (cj (R5 c 122 123) (cj (R5 c 123 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (cp (b146_137_128 c).out) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (cp (b146_137_133 c).out) (cj (R5 c 134 135) (cj (cp (b146_137_135 c).out) (cp (b146_137_136 c).out))))))))))))))))))))⟩

def b146_138_130 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 130 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 138)) (Nat.pow 2 130))) :=
  ⟨nd c (cj (R4 c 84 121) (R4 c 121 130))⟩

def b146_138_133 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 138)) (Nat.pow 2 133))) :=
  ⟨nd c (cj (R4 c 84 124) (R4 c 124 133))⟩

def b146_138_136 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 138)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 136))⟩

def b146_138_137 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 138)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 137))⟩

set_option maxHeartbeats 0 in
def b146_138 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 114) (cj (R5 c 114 116) (cj (R5 c 116 117) (cj (R5 c 117 118) (cj (R5 c 118 120) (cj (R5 c 120 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (cp (b146_138_130 c).out) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (cp (b146_138_133 c).out) (cj (R5 c 134 135) (cj (R5 c 135 136) (cj (cp (b146_138_136 c).out) (cp (b146_138_137 c).out))))))))))))))))))))))⟩

def b146_139_132 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 132 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 139)) (Nat.pow 2 132))) :=
  ⟨nd c (cj (R4 c 84 121) (R4 c 121 132))⟩

def b146_139_133 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 139)) (Nat.pow 2 133))) :=
  ⟨nd c (cj (R4 c 84 122) (R4 c 122 133))⟩

def b146_139_136 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 139)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 136))⟩

def b146_139_137 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 139)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 84 135) (R4 c 135 137))⟩

def b146_139_138 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 139)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 138))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_139 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 119) (cj (R5 c 119 120) (cj (R5 c 120 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (cp (b146_139_132 c).out) (cj (cp (b146_139_133 c).out) (cj (R5 c 134 135) (cj (R5 c 135 136) (cj (cp (b146_139_136 c).out) (cj (cp (b146_139_137 c).out) (cp (b146_139_138 c).out)))))))))))))))))))))))⟩

def b146_140_133 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 140)) (Nat.pow 2 133))) :=
  ⟨nd c (cj (R4 c 84 121) (R4 c 121 133))⟩

def b146_140_134 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 140)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R4 c 84 119) (R4 c 119 134))⟩

def b146_140_135 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 140)) (Nat.pow 2 135))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 135))⟩

def b146_140_136 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 140)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 136))⟩

def b146_140_137 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 140)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 84 135) (R4 c 135 137))⟩

def b146_140_138 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 140)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 138))⟩

def b146_140_139 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 140)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 84 138) (R4 c 138 139))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_140 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 121) (cj (R5 c 121 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (cp (b146_140_133 c).out) (cj (cp (b146_140_134 c).out) (cj (cp (b146_140_135 c).out) (cj (cp (b146_140_136 c).out) (cj (cp (b146_140_137 c).out) (cj (cp (b146_140_138 c).out) (cp (b146_140_139 c).out))))))))))))))))))))))))⟩

def b146_141_133 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 141)) (Nat.pow 2 133))) :=
  ⟨nd c (cj (R4 c 84 122) (R4 c 122 133))⟩

def b146_141_136 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 141)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 84 124) (R4 c 124 136))⟩

def b146_141_137 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 141)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 137))⟩

def b146_141_139 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 141)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 84 136) (R4 c 136 139))⟩

def b146_141_140 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 141)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 140))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_141 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (cp (b146_141_133 c).out) (cj (R5 c 134 135) (cj (R5 c 135 136) (cj (cp (b146_141_136 c).out) (cj (cp (b146_141_137 c).out) (cj (R5 c 138 139) (cj (cp (b146_141_139 c).out) (cp (b146_141_140 c).out))))))))))))))))))))))))⟩

def b146_142_125 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 125 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 142)) (Nat.pow 2 125))) :=
  ⟨nd c (cj (R4 c 84 122) (R4 c 122 125))⟩

def b146_142_133 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 142)) (Nat.pow 2 133))) :=
  ⟨nd c (cj (R4 c 84 123) (R4 c 123 133))⟩

def b146_142_136 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 142)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 136))⟩

def b146_142_138 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 142)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 84 119) (cj (R4 c 119 136) (R4 c 136 138)))⟩

def b146_142_139 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 142)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 84 136) (R4 c 136 139))⟩

def b146_142_140 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 142)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 84 135) (R4 c 135 140))⟩

def b146_142_141 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 142)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 141))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_142 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (cp (b146_142_125 c).out) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (cp (b146_142_133 c).out) (cj (R5 c 134 135) (cj (R5 c 135 136) (cj (cp (b146_142_136 c).out) (cj (R5 c 137 138) (cj (cp (b146_142_138 c).out) (cj (cp (b146_142_139 c).out) (cj (cp (b146_142_140 c).out) (cp (b146_142_141 c).out)))))))))))))))))))))))))⟩

def b146_143_127 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 127 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 143)) (Nat.pow 2 127))) :=
  ⟨nd c (cj (R4 c 84 123) (R4 c 123 127))⟩

def b146_143_133 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 143)) (Nat.pow 2 133))) :=
  ⟨nd c (cj (R4 c 84 123) (R4 c 123 133))⟩

def b146_143_138 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 143)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 138))⟩

def b146_143_139 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 143)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 84 135) (R4 c 135 139))⟩

def b146_143_140 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 143)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 84 121) (cj (R4 c 121 135) (R4 c 135 140)))⟩

def b146_143_141 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 143)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 84 135) (R4 c 135 141))⟩

def b146_143_142 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 143)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 84 135) (R4 c 135 142))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_143 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 122) (cj (R5 c 122 123) (cj (R5 c 123 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (cp (b146_143_127 c).out) (cj (R5 c 128 129) (cj (R5 c 129 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (cp (b146_143_133 c).out) (cj (R5 c 134 135) (cj (R5 c 135 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (cp (b146_143_138 c).out) (cj (cp (b146_143_139 c).out) (cj (cp (b146_143_140 c).out) (cj (cp (b146_143_141 c).out) (cp (b146_143_142 c).out)))))))))))))))))))))))))⟩

def b146_144_129 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 129 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 129))) :=
  ⟨nd c (cj (R4 c 84 122) (R4 c 122 129))⟩

def b146_144_133 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 133))) :=
  ⟨nd c (cj (R4 c 84 119) (R4 c 119 133))⟩

def b146_144_134 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 134))⟩

def b146_144_136 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 136))⟩

def b146_144_137 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 137))⟩

def b146_144_138 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 138))⟩

def b146_144_139 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 139))⟩

def b146_144_140 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 84 136) (R4 c 136 140))⟩

def b146_144_141 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 84 136) (R4 c 136 141))⟩

def b146_144_142 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 84 120) (cj (R4 c 120 135) (R4 c 135 142)))⟩

def b146_144_143 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R4 c 84 137) (R4 c 137 143))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_144 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (cp (b146_144_129 c).out) (cj (R5 c 130 132) (cj (R5 c 132 133) (cj (cp (b146_144_133 c).out) (cj (cp (b146_144_134 c).out) (cj (R5 c 135 136) (cj (cp (b146_144_136 c).out) (cj (cp (b146_144_137 c).out) (cj (cp (b146_144_138 c).out) (cj (cp (b146_144_139 c).out) (cj (cp (b146_144_140 c).out) (cj (cp (b146_144_141 c).out) (cj (cp (b146_144_142 c).out) (cp (b146_144_143 c).out)))))))))))))))))))))))))))⟩

def b146_145_131 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 131 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 131))) :=
  ⟨nd c (cj (R4 c 84 121) (R4 c 121 131))⟩

def b146_145_133 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 133))) :=
  ⟨nd c (cj (R4 c 84 122) (R4 c 122 133))⟩

def b146_145_136 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 136))⟩

def b146_145_137 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 137))⟩

def b146_145_138 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 84 135) (R4 c 135 138))⟩

def b146_145_139 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 84 131) (R4 c 131 139))⟩

def b146_145_140 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 140))⟩

def b146_145_141 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 84 136) (R4 c 136 141))⟩

def b146_145_142 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 84 135) (R4 c 135 142))⟩

def b146_145_143 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R4 c 84 138) (R4 c 138 143))⟩

def b146_145_144 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R4 c 84 121) (cj (R4 c 121 136) (R4 c 136 144)))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b146_145 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)) (Nat.pow 2 145))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (cp (b146_145_131 c).out) (cj (R5 c 132 133) (cj (cp (b146_145_133 c).out) (cj (R5 c 134 135) (cj (R5 c 135 136) (cj (cp (b146_145_136 c).out) (cj (cp (b146_145_137 c).out) (cj (cp (b146_145_138 c).out) (cj (cp (b146_145_139 c).out) (cj (cp (b146_145_140 c).out) (cj (cp (b146_145_141 c).out) (cj (cp (b146_145_142 c).out) (cj (cp (b146_145_143 c).out) (cp (b146_145_144 c).out)))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem s146 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 146)
    (hlo : ∃ x ∈ C, 128 ≤ x) (hhi : ∀ x ∈ C, x ≤ 1000000) :
    ∃ S ⊆ insert 159 (insert 146 C), ∃ T ⊆ insert 159 (insert 146 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨x0,hx0,hx0l⟩ := hlo
  obtain ⟨a,c,haC,hmax,h1,hf,hst⟩ := slice_core (by decide) cut_le St0.verified cert 128 143
    sb_ok 146 C (by decide) hC hsub (by decide) ⟨x0,hx0,by omega⟩ hno
  have h1 : 130 ≤ a := h1
  have h2 := hmax x0 hx0
  have h3 := hhi a haC
  have h4 := (Finset.mem_Ico.mp (hsub haC)).2
  exact cj (cp (b146_130 c).out) (cj (cp (b146_131 c).out) (cj (cp (b146_132 c).out) (cj (cp (b146_133 c).out) (cj (cp (b146_134 c).out) (cj (cp (b146_135 c).out) (cj (cp (b146_136 c).out) (cj (cp (b146_137 c).out) (cj (cp (b146_138 c).out) (cj (cp (b146_139 c).out) (cj (cp (b146_140 c).out) (cj (cp (b146_141 c).out) (cj (cp (b146_142 c).out) (cj (cp (b146_143 c).out) (cj (cp (b146_144 c).out) (cp (b146_145 c).out))))))))))))))) a (by omega) (by omega) hf hst

end N159

end OMA.SumDistinct9

theorem sub_H1 : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro a b C h1 h2 hb1 hb2 hba hC hsub hx _ _
  interval_cases a
  · interval_cases b
    · exact OMA.SumDistinct9.N159.s146 C hC hsub hx (fun x hx => by have := (Finset.mem_Ico.mp (hsub hx)).2; omega)

end

section

/-! Step Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2: largest element 159, second largest in [147,147].
The search engine below is reused from the merged proof of step
Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1.R1.H1 (N = 149); all credit for the engine goes to its authors. The
certificate tables and the search slices for N = 159 were recomputed for this step.

Search engine for nine-element sum-distinct sets, parametrised by the maximum N.
The bounds part (rank, envelope, certified stages) is adapted from the merged reduction
Erdos1.erdos_1.variants.least_N_9.R1.H2.R1; all credit for it goes to the authors of that
reduction. The search itself is a scalar free-mask descent written with raw Nat
operations so that the kernel evaluates it quickly. -/

namespace OMA.SumDistinct9H2

open Finset

/-- Carrier of a kernel-decided fact. Facts stated as definitions of this type are
checked one after the other, which keeps memory low. -/
structure Holds (p : Prop) : Type where
  out : p

def rank (A : Finset ℕ) (t : ℤ) : ℕ :=
  ∑ S ∈ A.powerset, if ((S.sum id : ℕ) : ℤ) ≤ t then 1 else 0

theorem rank_insert {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) (t : ℤ) :
    rank (insert a A) t = rank A t + rank A (t - a) := by
  unfold rank
  rw [sum_powerset_insert ha]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_insert (fun hh => ha (mem_powerset.mp hs hh)), id_eq, Nat.cast_add]
  change (if (a : ℤ) + ↑(s.sum id : ℕ) ≤ t then _ else _) =
    (if ↑(s.sum id : ℕ) ≤ t - ↑a then _ else _)
  split_ifs <;> omega

theorem rank_mono (A : Finset ℕ) {s t : ℤ} (h : s ≤ t) : rank A s ≤ rank A t := by
  unfold rank
  apply sum_le_sum
  intro S _
  split_ifs <;> omega

theorem rank_le (A : Finset ℕ) (t : ℤ) : rank A t ≤ 2 ^ A.card := by
  unfold rank
  calc
    _ ≤ ∑ _S ∈ A.powerset, 1 := sum_le_sum fun S _ => by split_ifs <;> omega
    _ = _ := by simp

def sums (A : Finset ℕ) := A.powerset.image (fun S => ((S.sum id : ℕ) : ℤ))

theorem rank_count {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N) (t : ℤ) :
    rank A t = ((sums A).filter (· ≤ t)).card := by
  have inj : Set.InjOn (fun S : Finset ℕ => ((S.sum id : ℕ) : ℤ)) (A.powerset : Set _) := by
    intro S hs T ht he
    change ((S.sum id : ℕ) : ℤ) = ((T.sum id : ℕ) : ℤ) at he
    exact congrArg Subtype.val (@h.2 ⟨S, hs⟩ ⟨T, ht⟩ (Int.ofNat_inj.mp he))
  rw [card_filter]
  unfold rank sums
  rw [sum_image inj]

theorem window {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (t : ℤ) (w : ℕ) : rank A (t+w) ≤ rank A t + w := by
  rw [rank_count h, rank_count h]
  let B := sums A
  have hs : B.filter (· ≤ t+w) ⊆ B.filter (· ≤ t) ∪ Ioc t (t+w) := by
    intro x hx
    obtain ⟨hx, hhi⟩ := mem_filter.mp hx
    by_cases hl : x ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hhi⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  simpa [B] using hh

theorem exists_rank {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    {m : ℕ} (hm : m ≤ 2 ^ A.card) : ∃ t : ℤ, rank A t = m := by
  have htotal : rank A (A.sum id : ℕ) = 2 ^ A.card := by
    unfold rank
    have he (s : Finset ℕ) (hs : s ∈ A.powerset) : ((s.sum id : ℕ) : ℤ) ≤ (A.sum id : ℕ) := by
      exact_mod_cast sum_le_sum_of_subset (mem_powerset.mp hs)
    rw [sum_congr rfl (fun s hs => if_pos (he s hs))]
    simp
  have hex : ∃ n : ℕ, m ≤ rank A ((n:ℤ)-1) :=
    ⟨A.sum id+1, by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, htotal] using hm⟩
  let n := Nat.find hex
  have hn : m ≤ rank A ((n:ℤ)-1) := Nat.find_spec hex
  refine ⟨(n:ℤ)-1, le_antisymm ?_ hn⟩
  cases heq : n with
  | zero =>
    unfold rank
    rw [sum_eq_zero (fun S _ => if_neg (by omega : ¬ ((S.sum id : ℕ) : ℤ) ≤ (0:ℕ)-1))]
    omega
  | succ k =>
    have hlt : ¬ m ≤ rank A ((k:ℤ)-1) := Nat.find_min hex (by change k < n; omega)
    have hw := window h ((k:ℤ)-1) 1
    simp only [Nat.cast_one, sub_add_cancel] at hw
    simpa [heq] using (show rank A (k:ℤ) ≤ m by omega)

def row : ℕ → ℕ
  | 0 => 0x400
  | 1 => 0x200800
  | 2 => 0x40100400c00
  | 3 => 0x8020080200701c0601000
  | 4 => 0x10040100401003c0f03c0e0380d02c0b0280801400
  | 5 => 0x2008020080200801f07c1f07c1e0781e0741d0701a0681a06419060160581504c100400f0340a01800
  | 6 => 0x401004010040100400fc3f0fc3f0fc3e0f83e0f83d0f43d0f03c0ec390e4390e4380e0380dc370d8340d0340cc330c8300c02f0b42a0a82a0a4290a0260982508c200801f0741a05816054130400c01c00
  | 7 => 0x802008020080200802007f1fc7f1fc7f1fc7e1f87e1f87e1f47d1f47d1f07c1f07b1ec7a1e0781e0781e0771dc771dc761d8761d4751d0721c8721c8711c4711c0701bc6d1b46d1b06c1ac691a4681986318c6318c6218862184611805e1785e1745d1705a1685915c541505414c53148501404f1344a1284911c44100401003f0fc3e0f03c0ec390d8360d4330c02c0b02b0a4260881d0741c0681704c0e02000
  | 8 => 0x100401004010040100401003fcff3fcff3fcff3fcfe3f8fe3f8fe3f8fd3f4fd3f4fd3f0fc3f0fc3ecfb3ecfa3e8f93dcf73dcf73dcf73d8f63d8f63d8f53d4f53d4f43d0f43ccf33c8f03c0f03c0f03bcef3bcef3b8ee3b8ed3b4ec3a8ea3a8ea3a4e93a4e83a0e7394e5394e4390e3384e1380de36cdb36cdb36cda368da368d9364d9360d835cd5354d5354d4350d434cd3348d0340d033ccf338cc330cb324c6318c6318c5314c5310c430cc1304c1300c02fcbd2f4bc2e8b72dcb72d8b62d4b32ccb22c0ad2b4ac2a8a728ca328ca3288a2288a1284a02789e2789d2749c2689a26497250942509324c922409023c8d2288a2248721080200801fc7f1f87c1f07b1e4761d8751cc701b06c1ac69198621745d1745c1705b164591605614c53148501344912448118430fc3a0e8390dc340c02b094250902207c1b0581002400
  | _ => 0

def expand (n m : ℕ) := ((row n) >>> (10*m)) % 1024

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : p n = true ∧ every p n = true := by simpa only [every, Bool.and_eq_true] using h
    by_cases he : i=n
    · simpa [he] using hh.1
    · exact ih hh.2 (by omega)

theorem every_intro {p : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → p i = true) :
    every p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [every,Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n),ih fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- The same test on the block lo, lo+1, ..., lo+n-1. -/
def everyFrom (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (lo+n) && everyFrom p lo n

theorem every_zero (p : ℕ → Bool) : every p 0 = true := rfl

theorem every_append {p : ℕ → Bool} {a n : ℕ} (c : ℕ) (h1 : every p a = true)
    (h2 : everyFrom p a n = true) (hc : a+n = c) : every p c = true := by
  subst hc
  induction n with
  | zero => exact h1
  | succ n ih =>
    have hh : p (a+n) = true ∧ everyFrom p a n = true := by
      simpa only [everyFrom,Bool.and_eq_true] using h2
    change every p (a+n+1) = true
    simp only [every,Bool.and_eq_true]
    exact ⟨hh.1,ih hh.2⟩

def rowCheck (n : ℕ) : Bool :=
  every (fun i => every (fun j => decide
    (expand (n+1) (i+j) ≤ expand n i + max i (expand n j))) (i+1)) (2^n+1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rowsChecked : every rowCheck 8 = true := by decide +kernel

theorem step_table (n : Fin 8) (i j : Fin (2^n.val+1)) (h : j ≤ i) :
    expand (n.val+1) (i.val+j.val) ≤ expand n.val i.val + max i.val (expand n.val j.val) := by
  have hx := every_spec rowsChecked n.isLt
  exact of_decide_eq_true (every_spec (every_spec (p := fun i => _) (show
    every _ (2^n.val+1) = true from hx) i.isLt) (Nat.lt_succ_of_le h))

theorem growth (A : Finset ℕ) (w : ℕ) (hw : ∀ x ∈ A, x ≤ w)
    (h8 : A.card ≤ 8) (t : ℤ) : expand A.card (rank A t) ≤ rank A (t+w) := by
  induction A using Finset.induction_on generalizing t with
  | empty =>
    simp only [rank, powerset_empty, sum_singleton, sum_empty, Nat.cast_zero, card_empty]
    split_ifs <;> first | decide | omega
  | @insert a A ha ih =>
    have hb : ∀ x ∈ A, x ≤ w := fun x hx => hw _ (mem_insert_of_mem hx)
    have haw := hw _ (mem_insert_self a A)
    rw [card_insert_of_notMem ha] at h8 ⊢
    rw [rank_insert ha, rank_insert ha]
    let i := rank A t
    let j := rank A (t-a)
    have ji : j ≤ i := rank_mono A (by omega)
    have hi := rank_le A t
    have hj := rank_le A (t-a)
    have hh := step_table ⟨A.card,by omega⟩ ⟨i, Nat.lt_succ_of_le hi⟩
      ⟨j,Nat.lt_succ_of_le hj⟩ ji
    have hb0 := ih hb (by omega) t
    have hb1 := ih hb (by omega) (t-a)
    have hs := rank_mono A (show t ≤ t + w - a by omega)
    have he : t - a + w = t + w - a := by ring
    rw [he] at hb1
    exact hh.trans (Nat.add_le_add hb0 (max_le hs hb1))


def minFrom (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 512
  | n+1 => min (f (lo+n)) (minFrom f lo n)

theorem minFrom_le (f : ℕ → ℕ) (lo n a : ℕ) (hlo : lo ≤ a) (hi : a < lo+n) :
    minFrom f lo n ≤ f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a = lo+n
    · rw [h]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

def envelope (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m - m
  | k+1,m,b =>
    let n := r+k
    minFrom (fun j =>
      let i := m-j
      let lo := expand n i-i
      let other := max (i-j) (expand n j-j)
      if lo+other ≤ b then
        minFrom (fun d => envelope r k i d + envelope r k j (b-d)) lo (b-other+1-lo)
      else 512) (m-2^n) (m/2+1-(m-2^n))

theorem envelope_sound (P B : Finset ℕ) (hd : Disjoint P B)
    (r w M : ℕ) (hr : B.card = r) (hr8 : r ≤ 8) (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M)
    (hP : ∀ x ∈ P, x ≤ M) (hsize : (P ∪ B).card ≤ 9) (t : ℤ) (b : ℕ)
    (hwin : rank (P ∪ B) (t+M) ≤ rank (P ∪ B) t+b) :
    envelope r P.card (rank (P ∪ B) t) b + rank (P ∪ B) t ≤ rank (P ∪ B) (t+w) := by
  induction P using Finset.induction_on generalizing b t with
  | empty =>
    simp only [empty_union,card_empty,envelope] at *
    have hh := growth B w hw (by omega) t
    rw [hr] at hh
    have hg := rank_mono B (show t ≤ t+w by omega)
    omega
  | @insert a P ha ih =>
    let U := P ∪ B
    have haB : a ∉ B := fun hx => disjoint_left.mp hd (mem_insert_self _ _) hx
    have haU : a ∉ U := fun hx => (mem_union.mp hx).elim ha haB
    have hdis : Disjoint P B := hd.mono_left (subset_insert _ _)
    have hcard : U.card = r+P.card := by rw [card_union_of_disjoint hdis,hr,Nat.add_comm]
    have hsmall : U.card ≤ 8 := by
      rw [insert_union,card_insert_of_notMem haU] at hsize
      omega
    have hU : ∀ x ∈ U, x ≤ M := by
      intro x hx
      exact (mem_union.mp hx).elim (fun h => hP _ (mem_insert_of_mem h)) (fun h => (hw _ h).trans hwM)
    have haM := hP _ (mem_insert_self _ _)
    let i := rank U t
    let j := rank U (t-a)
    let d := rank U (t+M)-i
    have hji : j ≤ i := rank_mono U (by omega)
    have hi := rank_le U t
    rw [hcard] at hi
    have h0 := growth U M hU hsmall t
    have h1 := growth U M hU hsmall (t-a)
    rw [hcard] at h0 h1
    have g0 := rank_mono U (show t ≤ t+M by omega)
    have g1 := rank_mono U (show t ≤ t+M-a by omega)
    have eqShift (z : ℕ) : t-a+z = t+z-a := by ring
    rw [eqShift] at h1
    rw [insert_union,rank_insert haU,rank_insert haU] at hwin
    change rank U (t+M) + rank U (t+M-a) ≤ i+j+b at hwin
    change expand (r+P.card) i ≤ rank U (t+M) at h0
    change expand (r+P.card) j ≤ rank U (t+M-a) at h1
    change i ≤ rank U (t+M) at g0
    change i ≤ rank U (t+M-a) at g1
    let L := expand (r+P.card) i-i
    let K := max (i-j) (expand (r+P.card) j-j)
    have hdlo : L ≤ d := by dsimp [L,d]; omega
    have hdhi : d+K ≤ b := by dsimp [d,K]; omega
    have e0 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) t d (by
      change rank U (t+M) ≤ i+d; dsimp [d]; omega)
    have e1 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) (t-a) (b-d) (by
      rw [eqShift]; change rank U (t+M-a) ≤ j+(b-d); dsimp [d]; omega)
    rw [eqShift] at e1
    rw [insert_union,rank_insert haU,rank_insert haU,card_insert_of_notMem ha]
    change envelope r (P.card+1) (i+j) b + (i+j) ≤ rank U (t+w) + rank U (t+w-a)
    unfold envelope
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    change (if L+K ≤ b then minFrom _ L (b-K+1-L) else 512) + (i+j) ≤ _
    rw [if_pos (by omega)]
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ d hdlo (by omega)) _) ?_
    change envelope r P.card i d + i ≤ rank U (t+w) at e0
    change envelope r P.card j (b-d) + j ≤ rank U (t+w-a) at e1
    omega


def bell (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let lo := expand n i-i
    let other := max (i-j) (expand n j-j)
    if lo+other ≤ b then minFrom (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
    else 512) (m-2^n) (m/2+1-(m-2^n))

theorem minFrom_mono (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) (a l : ℕ) :
    minFrom f a l ≤ minFrom g a l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact min_le_min (h _) ih

theorem bell_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bell n m b f ≤ bell n m b g := by
  apply minFrom_mono
  intro j
  dsimp only
  split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def digit (x i : ℕ) := (x >>> (8*i)) % 256

def stageRow (s : ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  if m < s.1 then 0 else (s.2.2.2 >>> (s.2.2.1*(m-s.1))) % (1 <<< s.2.2.1)

def lookup (s : ℕ × ℕ × ℕ × ℕ) (m b : ℕ) : ℕ :=
  let v := stageRow s m
  let lo := digit v 0
  if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0

def verifyStage (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  every (fun m =>
    let v := stageRow s m
    every (fun j =>
      let z := digit v (2+j)
      if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)) s.2.1

/-- One row of verifyStage, so that a stage can be checked in blocks of rows. -/
def rowOK (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (m : ℕ) : Bool :=
  let v := stageRow s m
  every (fun j =>
    let z := digit v (2+j)
    if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)

theorem verifyStage_of_rows (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ)
    (hn : s.2.1 = n) (h : every (rowOK s f) n = true) : verifyStage s f = true := by
  subst hn
  exact h

theorem lookup_le {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ}
    (h : verifyStage s f = true) (m b : ℕ) : lookup s m b ≤ f m b := by
  let v := stageRow s m
  let lo := digit v 0
  unfold lookup
  change (if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0) ≤ _
  split_ifs with hb
  · have row := every_spec (p := fun m => _) (show every _ s.2.1 = true from h) hb.1
    change every (fun j => if digit v (2+j) == 0 then true else
      decide (digit v (2+j) ≤ f m (lo+j))) (digit v 1) = true at row
    have cell := every_spec row (i := b-lo) (by omega)
    by_cases hz : digit v (2+(b-lo))=0
    · rw [hz]; omega
    · simp only [beq_iff_eq,if_neg hz,decide_eq_true_eq] at cell
      rwa [show lo+(b-lo)=b by omega] at cell
  · omega


def certified (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m-m
  | k+1,m,b => lookup (st r (k+1)) m b

def verifiedLayers (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) :=
  every (fun k => verifyStage (st r (k+1))
    (fun m b => bell (r+k) m b (certified st r k))) 8

/-- The layers can be checked one stage at a time (smaller kernel computations). -/
theorem verifiedLayers_intro (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (h : ∀ k, k < 8 → verifyStage (st r (k+1))
      (fun m b => bell (r+k) m b (certified st r k)) = true) :
    verifiedLayers st r = true := every_intro h

theorem certified_le (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r k m b : ℕ) (hk : k ≤ 8)
    (h : verifiedLayers st r = true) :
    certified st r k m b ≤ envelope r k m b := by
  induction k generalizing m b with
  | zero => exact le_rfl
  | succ k ih =>
    have hrow := every_spec (p := fun k => _) (show every _ 8 = true from h) (i := k) (by omega)
    exact (lookup_le hrow m b).trans (bell_mono _ _ _ fun i d => ih i d (by omega))

/-- Lower bound on the maximum of an r-element subset, from the certified envelope. -/
theorem bound_on_subset {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bound : ℕ → ℕ} {N : ℕ}
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → bound r ≤ certified st r (9-r) (cut r) N)
    {A B : Finset ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hc : A.card = 9) (hB : B ⊆ A) (hne : B.Nonempty) (h8 : B.card ≤ 8) :
    bound B.card ≤ B.max' hne := by
  let r := B.card
  have hr : 1 ≤ r := card_pos.mpr hne
  have hr8 : r ≤ 8 := h8
  have hm : cut r ≤ 512 := hcut r hr hr8
  obtain ⟨t,ht⟩ := exists_rank h (m := cut r) (by rw [hc]; exact hm)
  let P := A \ B
  have hU : P ∪ B = A := sdiff_union_of_subset hB
  have hp : P.card = 9-r := by rw [card_sdiff_of_subset hB,hc]
  let w := B.max' hne
  have hwM := (mem_Icc.mp (h.1 (hB (max'_mem B hne)))).2
  have hh := envelope_sound P B disjoint_sdiff_self_left r w N rfl h8
    (fun x hx => le_max' B x hx) hwM
    (fun _ hx => (mem_Icc.mp (h.1 (mem_sdiff.mp hx).1)).2) (by rw [hU,hc]) t N
    (by rw [hU]; exact window h _ _)
  rw [hU,hp,ht] at hh
  have hwidth := window h t w
  rw [ht] at hwidth
  have hb := (hcert r hr hr8).trans (certified_le st _ _ _ _ (by omega) (hv r hr hr8))
  change bound r ≤ w
  omega


/- Fast search engine: free masks, raw kernel-accelerated Nat operations, and
continuation-passing descent written with Nat.rec. -/

/-- Mask of the empty prefix: every offset in [-1450, 1450] is free except 0. -/
def FZ (c : Nat) : Nat := Nat.sub (Nat.sub (Nat.pow 2 (2*c+1)) 1) (Nat.pow 2 c)

def F0 : Nat := FZ 1450

/-- Add the element a, given as p = 2^a. -/
def fcommon (F p : Nat) : Nat := Nat.land (Nat.land F (Nat.mul F p)) (Nat.div F p)

/-- Candidates x with l = 2^lo ≤ 2^x < p = 2^hi that are free in F. -/
def fopts (l p F : Nat) : Nat := Nat.land (Nat.shiftRight F 1450) (Nat.sub p l)

/-- Existential over the set bits of bits, lowest first, in continuation-passing style. -/
noncomputable def pickK (q : Nat → Bool → Bool) (fuel bits : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun bits => Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits)
    (fun _ ih bits => Nat.rec (motive := fun _ => Bool) k
        (fun m _ => q (Nat.sub bits (Nat.land bits m)) (ih (Nat.land bits m))) bits) fuel bits

noncomputable def k1 (l1 p F : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts l1 p F)

noncomputable def levelK (nxt : Nat → Nat → Bool → Bool) (l p F : Nat) (k : Bool) : Bool :=
  pickK (fun q k' => nxt q (fcommon F q) k') 160 (fopts l p F) k

noncomputable def k2 (l1 l2 : Nat) := levelK (k1 l1) l2
noncomputable def k3 (l1 l2 l3 : Nat) := levelK (k2 l1 l2) l3
noncomputable def k4 (l1 l2 l3 l4 : Nat) := levelK (k3 l1 l2 l3) l4
noncomputable def k5 (l1 l2 l3 l4 l5 : Nat) := levelK (k4 l1 l2 l3 l4) l5
noncomputable def k6 (l1 l2 l3 l4 l5 l6 : Nat) := levelK (k5 l1 l2 l3 l4 l5) l6
noncomputable def k7 (l1 l2 l3 l4 l5 l6 l7 : Nat) := levelK (k6 l1 l2 l3 l4 l5 l6) l7
noncomputable def k8 (l1 l2 l3 l4 l5 l6 l7 l8 : Nat) := levelK (k7 l1 l2 l3 l4 l5 l6 l7) l8

theorem pickK_zero (q : Nat → Bool → Bool) (bits : Nat) (k : Bool) :
    pickK q 0 bits k = Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits := rfl

theorem pickK_succ_zero (q : Nat → Bool → Bool) (n : Nat) (k : Bool) :
    pickK q (n+1) 0 k = k := rfl

theorem pickK_succ_succ (q : Nat → Bool → Bool) (n m : Nat) (k : Bool) :
    pickK q (n+1) (m+1) k =
      q ((m+1) - ((m+1) &&& m)) (pickK q n ((m+1) &&& m) k) := rfl

/-- Clearing the lowest set bit keeps every other set bit. -/
theorem low_bit (b : ℕ) : ∀ i, (b+1).testBit i = true →
    ((b+1) &&& b).testBit i = true ∨ (b+1) - ((b+1) &&& b) = 2^i := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i hi
    rcases Nat.even_or_odd' b with ⟨h,hb | hb⟩
    · -- b+1 = 2h+1 is odd
      have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,show (b+1)/2 = b/2 by omega]
          simp
      rw [e]
      cases i with
      | zero => right; simp
      | succ i =>
        left
        rw [Nat.testBit_succ] at hi ⊢
        rwa [show (b+1)/2 = b/2 by omega] at hi
    · -- b+1 = 2(h+1) is even
      have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega,show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega,Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        rw [Nat.testBit_succ,show (b+1)/2 = h+1 by omega] at hi
        rcases ih h (by omega) i hi with h1 | h1
        · left
          rw [Nat.testBit_succ,show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]
          exact h1
        · right
          rw [pow_succ]
          omega

theorem pickK_true {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) :
    ∀ fuel bits, pickK q fuel bits true = true := by
  intro fuel
  induction fuel with
  | zero => intro bits; cases bits <;> rfl
  | succ n ih =>
    intro bits
    cases bits with
    | zero => rfl
    | succ m => rw [pickK_succ_succ,ih]; exact hq _

theorem pickK_complete {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) {i : ℕ}
    (hi : ∀ k, q (2^i) k = true) :
    ∀ fuel bits k, bits.testBit i = true → pickK q fuel bits k = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m => rfl
  | succ n ih =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m =>
      rw [pickK_succ_succ]
      rcases low_bit m i hb with h | h
      · rw [ih _ k h]; exact hq _
      · rw [h]; exact hi _

/-- A clear bit n of the free mask F of P, inside the window, is a signed difference of
two subset sums of P (shifted by the centre 1450). -/
def FreeSound (P : Finset ℕ) (F : ℕ) : Prop :=
  ∀ n, P.sum id ≤ n → n + P.sum id ≤ 2900 → F.testBit n = false →
    ∃ S ⊆ P, ∃ T ⊆ P, n + T.sum id = 1450 + S.sum id

theorem FZ_bit (c n : ℕ) (hn : n ≤ 2*c) (hb : (FZ c).testBit n = false) : n = c := by
  have hx : 0 < 2^c := Nat.two_pow_pos c
  have e1 : (2:ℕ)^(2*c+1) = 2^(c+1) * 2^c := by rw [← pow_add]; congr 1; omega
  have e2 : (2:ℕ)^(c+1) = 2 * 2^c := by rw [pow_succ,mul_comm]
  have e : FZ c = 2^(c+1) * (2^c-1) + (2^c-1) := by
    change 2^(2*c+1) - 1 - 2^c = _
    rw [e1,Nat.mul_sub,mul_one]
    have h3 : 2^(c+1) ≤ 2^(c+1) * 2^c := Nat.le_mul_of_pos_right _ hx
    generalize 2^(c+1) * 2^c = y at *
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  have hlt : 2^c-1 < 2^(c+1) := by
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  rw [e,Nat.testBit_two_pow_mul_add _ hlt] at hb
  split_ifs at hb with h
  · simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hb; omega
  · simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hb; omega

theorem free_empty : FreeSound ∅ F0 := by
  intro n _ hn hb
  simp only [sum_empty,Nat.add_zero] at hn
  have h := FZ_bit 1450 n (by omega) hb
  refine ⟨∅,Subset.rfl,∅,Subset.rfl,?_⟩
  simp only [sum_empty,Nat.add_zero]
  omega

theorem fcommon_bit (F a n : ℕ) : (fcommon F (2^a)).testBit n =
    (F.testBit n && (decide (a ≤ n) && F.testBit (n-a)) && F.testBit (a+n)) := by
  have e : fcommon F (2^a) = F &&& (F <<< a) &&& (F >>> a) := by
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]; rfl
  rw [e]
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,ge_iff_le]

theorem free_insert {P : Finset ℕ} {F a : ℕ} (h : FreeSound P F) (ha : a ∉ P) :
    FreeSound (insert a P) (fcommon F (2^a)) := by
  intro n h1 h2 hb
  have hs : (insert a P).sum id = a + P.sum id := sum_insert ha
  rw [hs] at h1 h2
  rw [fcommon_bit] at hb
  have hle : a ≤ n := by omega
  simp only [hle,decide_true,Bool.true_and,Bool.and_eq_false_iff] at hb
  rcases hb with (hb | hb) | hb
  · obtain ⟨S,hS,T,hT,he⟩ := h n (by omega) (by omega) hb
    exact ⟨S,hS.trans (subset_insert _ _),T,hT.trans (subset_insert _ _),he⟩
  · obtain ⟨S,hS,T,hT,he⟩ := h (n-a) (by omega) (by omega) hb
    refine ⟨insert a S,insert_subset_insert _ hS,T,hT.trans (subset_insert _ _),?_⟩
    have hs' : (insert a S).sum id = a + S.sum id := sum_insert (fun hx => ha (hS hx))
    rw [hs']
    omega
  · obtain ⟨S,hS,T,hT,he⟩ := h (a+n) (by omega) (by omega) hb
    refine ⟨S,hS.trans (subset_insert _ _),insert a T,insert_subset_insert _ hT,?_⟩
    have hs' : (insert a T).sum id = a + T.sum id := sum_insert (fun hx => ha (hT hx))
    rw [hs']
    omega

theorem fopts_bit {lo hi F x : ℕ} (h1 : lo ≤ x) (h2 : x < hi)
    (hf : F.testBit (1450+x) = true) : (fopts (2^lo) (2^hi) F).testBit x = true := by
  have e : fopts (2^lo) (2^hi) F = (F >>> 1450) &&& (2^hi - 2^lo) := rfl
  have e2 : 2^hi - 2^lo = 2^lo * (2^(hi-lo) - 1) := by
    rw [Nat.mul_sub,mul_one,← pow_add]
    congr 2
    omega
  rw [e,e2,Nat.testBit_and,Nat.testBit_shiftRight,hf,Nat.testBit_two_pow_mul]
  simp only [Nat.testBit_two_pow_sub_one,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
  omega

/-- The standing assumptions: A is a nine-element set with distinct subset sums inside
[1,N], N ≤ 160, and bd r bounds the largest of any r elements from below. -/
def Ctx (A : Finset ℕ) (N : ℕ) (bd : ℕ → ℕ) : Prop :=
  Erdos1.IsSumDistinctSet A N ∧ A.card = 9 ∧ N ≤ 160 ∧
    ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 → bd B.card ≤ B.max' hne

theorem free_allowed {A P : Finset ℕ} {N F x : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
    (hP : P ⊆ A) (hF : FreeSound P F) (hxP : x ∉ P) (hxA : x ∈ A) :
    F.testBit (1450+x) = true := by
  obtain ⟨h,hc,hN,_⟩ := c
  have hsum : (insert x P).sum id ≤ 1440 := by
    have hsub : insert x P ⊆ A := insert_subset_iff.mpr ⟨hxA,hP⟩
    have h1 : (insert x P).sum id ≤ A.sum id := sum_le_sum_of_subset hsub
    have h2 : A.sum id ≤ A.card • N :=
      sum_le_card_nsmul A id N fun y hy => (mem_Icc.mp (h.1 hy)).2
    rw [hc,smul_eq_mul] at h2
    omega
  have hs : (insert x P).sum id = x + P.sum id := sum_insert hxP
  rw [hs] at hsum
  by_contra hb
  obtain ⟨S,hS,T,hT,he⟩ := hF (1450+x) (by omega) (by omega) (by simpa using hb)
  have hT' : insert x T ⊆ A := insert_subset_iff.mpr ⟨hxA,hT.trans hP⟩
  have hSum : S.sum id = (insert x T).sum id := by
    have hs' : (insert x T).sum id = x + T.sum id := sum_insert (fun hx => hxP (hT hx))
    rw [hs']
    omega
  have eqST := congrArg Subtype.val (@h.2 ⟨S,mem_powerset.mpr (hS.trans hP)⟩
    ⟨insert x T,mem_powerset.mpr hT'⟩ hSum)
  change S = insert x T at eqST
  exact hxP (hS (eqST.symm ▸ mem_insert_self x T))

/-- Search state: j further elements of A, all below hi, remain to be chosen, and F is a
sound free mask of the chosen ones. -/
def St (A : Finset ℕ) (j hi F : ℕ) : Prop :=
  ∃ B P : Finset ℕ, B.card = j ∧ B ⊆ A ∧ P ⊆ A ∧ Disjoint B P ∧ FreeSound P F ∧
    ∀ x ∈ B, x < hi

theorem st_step {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j hi F : ℕ}
    (hj : j+1 ≤ 8) (h : St A (j+1) hi F) :
    ∃ a, bd (j+1) ≤ a ∧ a < hi ∧ F.testBit (1450+a) = true ∧
      St A j a (fcommon F (Nat.pow 2 a)) := by
  obtain ⟨B,P,hk,hB,hP,hdis,hF,hhi⟩ := h
  have hne : B.Nonempty := card_pos.mp (by omega)
  have ha := max'_mem B hne
  have haP : B.max' hne ∉ P := disjoint_left.mp hdis ha
  have hl := c.2.2.2 B hB hne (by omega)
  rw [hk] at hl
  refine ⟨B.max' hne,hl,hhi _ ha,free_allowed c hP hF haP (hB ha),
    B.erase (B.max' hne),insert (B.max' hne) P,?_,(erase_subset _ _).trans hB,
    insert_subset_iff.mpr ⟨hB ha,hP⟩,?_,free_insert hF haP,?_⟩
  · rw [card_erase_of_mem ha,hk]; rfl
  · refine disjoint_left.mpr fun x hx hp => ?_
    exact (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx
    exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

def Complete (A : Finset ℕ) (j : ℕ) (nxt : Nat → Nat → Bool → Bool) : Prop :=
  ∀ hi F, St A j hi F → ∀ k, nxt (Nat.pow 2 hi) F k = true

def Mono (nxt : Nat → Nat → Bool → Bool) : Prop := ∀ p F, nxt p F true = true

theorem level_mono {nxt : Nat → Nat → Bool → Bool} (hm : Mono nxt) (l : ℕ) :
    Mono (levelK nxt l) := fun _ F => pickK_true (fun q => hm q (fcommon F q)) _ _

/-- A chunk: the next element a lies in [lo,hi). -/
theorem range_true {A : Finset ℕ} {j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A j nxt) (hm : Mono nxt) {lo hi a F : ℕ} (h1 : lo ≤ a) (h2 : a < hi)
    (hf : F.testBit (1450+a) = true) (hst : St A j a (fcommon F (Nat.pow 2 a))) (k : Bool) :
    levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F k = true :=
  pickK_complete (q := fun q k' => nxt q (fcommon F q) k') (fun q => hm q (fcommon F q))
    (fun k' => hc a _ hst k') _ _ _ (fopts_bit h1 h2 hf)

theorem level_complete {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j : ℕ}
    (hj : j+1 ≤ 8) {nxt : Nat → Nat → Bool → Bool} (hc : Complete A j nxt) (hm : Mono nxt) :
    Complete A (j+1) (levelK nxt (Nat.pow 2 (bd (j+1)))) := by
  intro hi F h k
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c hj h
  exact range_true hc hm h1 h2 hf hst k

theorem k1_mono (l : ℕ) : Mono (k1 l) := by
  intro p F
  unfold k1
  cases fopts l p F <;> rfl

theorem k1_complete {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) :
    Complete A 1 (k1 (Nat.pow 2 (bd 1))) := by
  intro hi F h k
  obtain ⟨a,h1,h2,hf,_⟩ := st_step c (by decide) h
  have hb := fopts_bit h1 h2 hf
  change (fopts (2^(bd 1)) (2^hi) F).testBit a = true at hb
  change Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts (2^(bd 1)) (2^hi) F) = true
  cases he : fopts (2^(bd 1)) (2^hi) F with
  | zero => rw [he] at hb; simp at hb
  | succ m => rfl

theorem st_start {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) (hN : N ∈ A) :
    St A 8 N (fcommon F0 (Nat.pow 2 N)) := by
  refine ⟨A.erase N,{N},?_,erase_subset _ _,singleton_subset_iff.mpr hN,?_,?_,?_⟩
  · rw [card_erase_of_mem hN,c.2.1]
  · simp
  · exact free_insert free_empty (notMem_empty _)
  · intro x hx
    exact lt_of_le_of_ne (mem_Icc.mp (c.1.1 (mem_of_mem_erase hx))).2 (mem_erase.mp hx).1

theorem k2_mono (l1 l2 : ℕ) : Mono (k2 l1 l2) := level_mono (k1_mono l1) l2
theorem k3_mono (l1 l2 l3 : ℕ) : Mono (k3 l1 l2 l3) := level_mono (k2_mono l1 l2) l3
theorem k4_mono (l1 l2 l3 l4 : ℕ) : Mono (k4 l1 l2 l3 l4) := level_mono (k3_mono l1 l2 l3) l4
theorem k5_mono (l1 l2 l3 l4 l5 : ℕ) : Mono (k5 l1 l2 l3 l4 l5) :=
  level_mono (k4_mono l1 l2 l3 l4) l5
theorem k6_mono (l1 l2 l3 l4 l5 l6 : ℕ) : Mono (k6 l1 l2 l3 l4 l5 l6) :=
  level_mono (k5_mono l1 l2 l3 l4 l5) l6
theorem k7_mono (l1 l2 l3 l4 l5 l6 l7 : ℕ) : Mono (k7 l1 l2 l3 l4 l5 l6 l7) :=
  level_mono (k6_mono l1 l2 l3 l4 l5 l6) l7

section
variable {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
include c

theorem k2_complete : Complete A 2 (k2 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))) :=
  level_complete c (by decide) (k1_complete c) (k1_mono _)
theorem k3_complete :
    Complete A 3 (k3 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3))) :=
  level_complete c (by decide) (k2_complete c) (k2_mono _ _)
theorem k4_complete : Complete A 4 (k4 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4))) :=
  level_complete c (by decide) (k3_complete c) (k3_mono _ _ _)
theorem k5_complete : Complete A 5 (k5 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5))) :=
  level_complete c (by decide) (k4_complete c) (k4_mono _ _ _ _)
theorem k6_complete : Complete A 6 (k6 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))) :=
  level_complete c (by decide) (k5_complete c) (k5_mono _ _ _ _ _)
theorem k7_complete : Complete A 7 (k7 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))
    (Nat.pow 2 (bd 7))) :=
  level_complete c (by decide) (k6_complete c) (k6_mono _ _ _ _ _ _)

end

/-- Glue. cb are the certified envelope bounds, sb the bounds used by the search. sb may
exceed cb at r = 8 up to f8 (a known lower bound for the second largest value b) and at
r = 7 up to f7 (a known lower bound for some element of C). If no search state of the
root exists for any admissible set, the set N, b, C has a subset-sum collision. -/
theorem collision_fast {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut cb sb : ℕ → ℕ} {N : ℕ}
    (hN : N ≤ 160)
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → cb r ≤ certified st r (9-r) (cut r) N)
    (f7 f8 : ℕ)
    (hsb : ∀ r, 1 ≤ r → r ≤ 8 → sb r ≤ cb r ∨ (r = 8 ∧ sb r ≤ f8) ∨ (r = 7 ∧ sb r ≤ f7))
    (hrej : ∀ A : Finset ℕ, Ctx A N sb → ¬ St A 8 N (fcommon F0 (Nat.pow 2 N)))
    (b : ℕ) (C : Finset ℕ) (hba : b < N) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 b)
    (h8 : f8 ≤ b) (h7 : ∃ x ∈ C, f7 ≤ x) :
    ∃ S ⊆ insert N (insert b C), ∃ T ⊆ insert N (insert b C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hlt : ∀ x ∈ C, 1 ≤ x ∧ x < b := fun x hx => mem_Ico.mp (hsub hx)
  have hbC : b ∉ C := fun hx => by have := (hlt b hx).2; omega
  have hNbC : N ∉ insert b C := by
    intro hx
    rcases mem_insert.mp hx with e | hx
    · omega
    · have := (hlt N hx).2; omega
  let A := insert N (insert b C)
  have hc : A.card = 9 := by
    simp only [A,card_insert_of_notMem hNbC,card_insert_of_notMem hbC,hC]
  have hmem : N ∈ A := mem_insert_self _ _
  have hbA : b ∈ A := mem_insert_of_mem (mem_insert_self _ _)
  have hCA : C ⊆ A := fun x hx => mem_insert_of_mem (mem_insert_of_mem hx)
  obtain ⟨x0,hx0,hx0f⟩ := h7
  have hb1 : 1 ≤ b := by have := hlt x0 hx0; omega
  have h : Erdos1.IsSumDistinctSet A N := by
    refine ⟨fun x hx => ?_,?_⟩
    · rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      · have := hlt x hx
        exact mem_Icc.mpr ⟨by omega,by omega⟩
    · rintro ⟨S,hS⟩ ⟨T,hT⟩ heq
      apply Subtype.ext
      by_contra hne
      exact hno ⟨S,mem_powerset.mp hS,T,mem_powerset.mp hT,hne,heq⟩
  have split : ∀ x ∈ A, x = N ∨ x = b ∨ x ∈ C := fun x hx => by
    rcases mem_insert.mp hx with e | hx
    · exact Or.inl e
    · exact Or.inr (mem_insert.mp hx)
  have hbound : ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 →
      sb B.card ≤ B.max' hne := by
    intro B hB hne hB8
    have h0 := bound_on_subset hcut hv hcert h hc hB hne hB8
    rcases hsb B.card (card_pos.mpr hne) hB8 with h1 | ⟨hr,h1⟩ | ⟨hr,h1⟩
    · exact h1.trans h0
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; omega
      have hBC : B ⊆ C := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact e
      have := card_le_card hBC
      omega
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; have := (hlt x0 hx0).2; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; have := (hlt x0 hx0).2; omega
      by_cases hxB : x0 ∈ B
      · have := le_max' B x0 hxB; omega
      have hBC : B ⊆ C.erase x0 := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact mem_erase.mpr ⟨fun e' => hxB (e' ▸ hx),e⟩
      have := card_le_card hBC
      rw [card_erase_of_mem hx0] at this
      omega
  have c : Ctx A N sb := ⟨h,hc,hN,hbound⟩
  exact hrej A c (st_start c hmem)

/-- Slice of the search: second largest value b fixed. If the set N, b, C had distinct
subset sums, its third largest value a (the largest element of C) would be a free
candidate at the node of N and b, and the search state below it would exist. -/
theorem slice_core {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut cb sb : ℕ → ℕ} {N : ℕ}
    (hN : N ≤ 160)
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → cb r ≤ certified st r (9-r) (cut r) N)
    (f7 f8 : ℕ)
    (hsb : ∀ r, 1 ≤ r → r ≤ 8 → sb r ≤ cb r ∨ (r = 8 ∧ sb r ≤ f8) ∨ (r = 7 ∧ sb r ≤ f7))
    (b : ℕ) (C : Finset ℕ) (hba : b < N) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 b)
    (h8 : f8 ≤ b) (h7 : ∃ x ∈ C, f7 ≤ x)
    (hno : ¬ ∃ S ⊆ insert N (insert b C), ∃ T ⊆ insert N (insert b C),
      S ≠ T ∧ S.sum id = T.sum id) :
    ∃ a, Ctx (insert N (insert b C)) N sb ∧ a ∈ C ∧ (∀ x ∈ C, x ≤ a) ∧ sb 7 ≤ a ∧
      (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)).testBit (1450+a) = true ∧
      St (insert N (insert b C)) 6 a
        (fcommon (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)) (Nat.pow 2 a)) := by
  have hlt : ∀ x ∈ C, 1 ≤ x ∧ x < b := fun x hx => mem_Ico.mp (hsub hx)
  have hbC : b ∉ C := fun hx => by have := (hlt b hx).2; omega
  have hNbC : N ∉ insert b C := by
    intro hx
    rcases mem_insert.mp hx with e | hx
    · omega
    · have := (hlt N hx).2; omega
  let A := insert N (insert b C)
  have hc : A.card = 9 := by
    simp only [A,card_insert_of_notMem hNbC,card_insert_of_notMem hbC,hC]
  have hmem : N ∈ A := mem_insert_self _ _
  have hbA : b ∈ A := mem_insert_of_mem (mem_insert_self _ _)
  have hCA : C ⊆ A := fun x hx => mem_insert_of_mem (mem_insert_of_mem hx)
  obtain ⟨x0,hx0,hx0f⟩ := h7
  have hb1 : 1 ≤ b := by have := hlt x0 hx0; omega
  have h : Erdos1.IsSumDistinctSet A N := by
    refine ⟨fun x hx => ?_,?_⟩
    · rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      · have := hlt x hx
        exact mem_Icc.mpr ⟨by omega,by omega⟩
    · rintro ⟨S,hS⟩ ⟨T,hT⟩ heq
      apply Subtype.ext
      by_contra hne
      exact hno ⟨S,mem_powerset.mp hS,T,mem_powerset.mp hT,hne,heq⟩
  have split : ∀ x ∈ A, x = N ∨ x = b ∨ x ∈ C := fun x hx => by
    rcases mem_insert.mp hx with e | hx
    · exact Or.inl e
    · exact Or.inr (mem_insert.mp hx)
  have hbound : ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 →
      sb B.card ≤ B.max' hne := by
    intro B hB hne hB8
    have h0 := bound_on_subset hcut hv hcert h hc hB hne hB8
    rcases hsb B.card (card_pos.mpr hne) hB8 with h1 | ⟨hr,h1⟩ | ⟨hr,h1⟩
    · exact h1.trans h0
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; omega
      have hBC : B ⊆ C := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact e
      have := card_le_card hBC
      omega
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; have := (hlt x0 hx0).2; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; have := (hlt x0 hx0).2; omega
      by_cases hxB : x0 ∈ B
      · have := le_max' B x0 hxB; omega
      have hBC : B ⊆ C.erase x0 := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact mem_erase.mpr ⟨fun e' => hxB (e' ▸ hx),e⟩
      have := card_le_card hBC
      rw [card_erase_of_mem hx0] at this
      omega
  have c : Ctx A N sb := ⟨h,hc,hN,hbound⟩
  have hne : C.Nonempty := card_pos.mp (by omega)
  have ha := max'_mem C hne
  have hbN : b ∉ ({N} : Finset ℕ) := fun hx => by have := mem_singleton.mp hx; omega
  have hPA : insert b ({N} : Finset ℕ) ⊆ A :=
    insert_subset_iff.mpr ⟨hbA,singleton_subset_iff.mpr hmem⟩
  have hF : FreeSound (insert b ({N} : Finset ℕ)) (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)) :=
    free_insert (free_insert free_empty (notMem_empty _)) hbN
  have haP : C.max' hne ∉ insert b ({N} : Finset ℕ) := by
    intro hp
    rcases mem_insert.mp hp with e | hp
    · exact hbC (e ▸ ha)
    · have := mem_singleton.mp hp; have := (hlt _ ha).2; omega
  have hl := hbound C hCA hne (by omega)
  rw [hC] at hl
  refine ⟨C.max' hne,c,ha,fun x hx => le_max' C x hx,hl,
    free_allowed c hPA hF haP (hCA ha),
    C.erase (C.max' hne),insert (C.max' hne) (insert b {N}),?_,
    (erase_subset _ _).trans hCA,insert_subset_iff.mpr ⟨hCA ha,hPA⟩,?_,free_insert hF haP,?_⟩
  · rw [card_erase_of_mem ha,hC]
  · refine disjoint_left.mpr fun x hx hp => ?_
    have hxC := mem_of_mem_erase hx
    rcases mem_insert.mp hp with e | hp
    · exact (mem_erase.mp hx).1 e
    rcases mem_insert.mp hp with e | hp
    · exact hbC (e ▸ hxC)
    · have := mem_singleton.mp hp; have := (hlt x hxC).2; omega
  · intro x hx
    exact lt_of_le_of_ne (le_max' C x (mem_of_mem_erase hx)) (mem_erase.mp hx).1


namespace St159

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1,1 => (0,2,1232,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101970200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009800)
  | 1,2 => (0,2,1232,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101970300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009800)
  | 1,3 => (0,2,1232,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101970400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009800)
  | 1,4 => (0,2,1232,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101970500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009800)
  | 1,5 => (0,2,1232,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101970600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009800)
  | 1,6 => (0,2,1232,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101970700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009800)
  | 1,7 => (0,2,1224,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019708000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009701)
  | 1,8 => (1,2,24,0x1019f)
  | 2,1 => (0,9,352,0x1c000000000000000000000000000001010101010101010101010101010101010101010101010101010101011d010000000000000000000000000000020202020202020202020202020202020202020202020202020202021c020000000000000000000000000000020202020202020202020202020202020202020202020202020202021c030000000000000000000000000000000000000000000000000000000000000000000000000000000000031d030000000000000000000000000001010101010101010101010101010101010101010101010101010101011d04000000000000000000000202020202020202020202020202020202020202020202020202020202020202200400000000000000020202020202020202020202020202020202020202020202020202020202020202020223030000000000000000000000000000000000000000000000000000000000000000000000000000000000002a00)
  | 2,2 => (0,17,352,0x1700000000000000000000000000000000000000010101010101010101010101010101010101010101010101180100000000000000000000000000000000000202020202020202020202020202020202020202020202020219020000000000000000000000000000000002020202020202020202020202020202020202020202020202021a030000000000000000000000000000000000000000000000000000000000000000000000000000000000001b040000000000000000000000000001010101010101010101010101010101010101010101010101010101041d040000000000000000000000000000000202020202020202020202020202020202020202020202020202021b050000000000000000000000000000000002020202020202020202020202020202020202020202020202031a060000000000000000000000000000000000000000000000000000000000000000000000000000000003041b060000000000000000000000000000000001010101010101010101010101010101010101010101010101041a070000000000000000000000000000000202020202020202020202020202020202020202020202020202041b070000000000000000000000000002020202020202020202020202020202020202020202020202020202051d060000000000000000000000000000000000000000000000000000000000000000000000000000000000031c070000000000000000000000000001010101010101010101010101010101010101010101010101010101011d07000000000000000000000202020202020202020202020202020202020202020202020202020202020202200600000000000000020202020202020202020202020202020202020202020202020202020202020202020223040000000000000000000000000000000000000000000000000000000000000000000000000000000000002a00)
  | 2,3 => (0,33,352,0xc000000000000000000000000000000000000000000000000000000000000010101010101010101010101010d010000000000000000000000000000000000000000000000000000000002020202020202020202020202020e020000000000000000000000000000000000000000000000000000000002020202020202020202020202020e030000000000000000000000000000000000000000000000000000000000000000000000000000000000000e040000000000000000000000000000000000000000000000000000000001010101010101010101010101010e050000000000000000000000000000000000000000000000000000000002020202020202020202020202050e050000000000000000000000000000000000000000000000000000000002020202020202020202020202030e060000000000000000000000000000000000000000000000000000000000000000000000000000000000040e07000000000000000000000000000000000000000000000000000001010101010101010101010101010104100800000000000000000000000000000000000000000000000202020202020202020202020202020202020613080000000000000000000000000000000000000000000002020202020202020202020202020202020203061409000000000000000000000000000000000000000000000000000000000000000000000000000000000304150a000000000000000000000000000000000000000101010101010101010101010101010101010101010406170a000000000000000000000000000000000000020202020202020202020202020202020202020202020204180b0000000000000000000000000000000002020202020202020202020202020202020202020202020202021a0b0000000000000000000000000000000000000000000000000000000000000000000000000000000006091d0a0000000000000000000000000000000101010101010101010101010101010101010101010101010104071b0b000000000000000000000000000000000002020202020202020202020202020202020202020202020205190c000000000000000000000000000000000000020202020202020202020202020202020202020202030303180c000000000000000000000000000000000000000000000000000000000000000000000000000000030304180d000000000000000000000000000000000000000101010101010101010101010101010101010101010405170d000000000000000000000000000000000000020202020202020202020202020202020202020202020506180c000000000000000000000000000000000000020202020202020202020202020202020202020202020306180d000000000000000000000000000000000000000000000000000000000000000000000000000000030306180d0000000000000000000000000000000001010101010101010101010101010101010101010101010404061a0c0000000000000000000000000002020202020202020202020202020202020202020202020202040404071d0a0000000000000000000000000000000202020202020202020202020202020202020202020202020202051b0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000031b0b0000000000000000000000000001010101010101010101010101010101010101010101010101010101011d0a000000000000000000000202020202020202020202020202020202020202020202020202020202020202200800000000000000020202020202020202020202020202020202020202020202020202020202020202020223050000000000000000000000000000000000000000000000000000000000000000000000000000000000002a00)
  | 2,4 => (0,62,352,0x2010300000000000000000000000000000000000000000000000000000000000000000000000000000000000002040000000000000000000000000000000000000000000000000000000000000000000000000000000101010305000000000000000000000000000000000000000000000000000000000000000000000000000002020202040600000000000000000000000000000000000000000000000000000000000000000000000002020202020606060000000000000000000000000000000000000000000000000000000000000000000000000000000000040707000000000000000000000000000000000000000000000000000000000000000000000101010101010105080800000000000000000000000000000000000000000000000000000000000000000002020202020202020509090000000000000000000000000000000000000000000000000000000000000000020202020202020202030a0a0000000000000000000000000000000000000000000000000000000000000000000000000000000004080c0a0000000000000000000000000000000000000000000000000000000000010101010101010101010104080d0b0000000000000000000000000000000000000000000000000000000002020202020202020202020202060e0c0000000000000000000000000000000000000000000000000000000002020202020202020202020203060e0d0000000000000000000000000000000000000000000000000000000000000000000000000000000304080e0d0000000000000000000000000000000000000000000000000000000001010101010101010101010104060e0e0000000000000000000000000000000000000000000000000000000000020202020202020202020202040d0f0000000000000000000000000000000000000000000000000000000002020202020202020202020202020e0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000e100000000000000000000000000000000000000000000000000000000000010101010101010101010101070d10000000000000000000000000000000000000000000000000000000000202020202020202020202050b0e0e0f00000000000000000000000000000000000000000000000000000000020202020202020202020203090c0e1000000000000000000000000000000000000000000000000000000000000000000000000000000004070a0d110000000000000000000000000000000000000000000000000000000000010101010101010101010405080d120000000000000000000000000000000000000000000000000000000002020202020202020202020505060e120000000000000000000000000000000000000000000000000000000000020202020202020202030303070d130000000000000000000000000000000000000000000000000000000000000000000000000000030304070d140000000000000000000000000000000000000000000000000000000001010101010101010101010405090e140000000000000000000000000000000000000000000000000000000002020202020202020202020202060e150000000000000000000000000000000000000000000000000000000000020202020202020202020206090d1500000000000000000000000000000000000000000000000000000000000000000000000000000407080c0e1400000000000000000000000000000000000000000000000000000000010101010101010101010405080c0e150000000000000000000000000000000000000000000000000000000000020202020202020202020505090d1600000000000000000000000000000000000000000000000000000000020202020202020202030303070c0e1600000000000000000000000000000000000000000000000000000000000000000000000000030304070a0e170000000000000000000000000000000000000000000000000000010101010101010101010101040407081017000000000000000000000000000000000000000000000002020202020202020202020202020205060a0c131600000000000000000000000000000000000000000000020202020202020202020202020202020305080a141700000000000000000000000000000000000000000000000000000000000000000000000000030306060816170000000000000000000000000000000000010101010101010101010101010101010101010104040606061916000000000000000000000000000202020202020202020202020202020202020202020202040404070d101d14000000000000000000000000000000020202020202020202020202020202020202020202020202050b0e1b15000000000000000000000000000000000000000000000000000000000000000000000000000000000609191600000000000000000000000000000000000001010101010101010101010101010101010101010104070a1816000000000000000000000000000000000000000000020202020202020202020202020202020202020508151700000000000000000000000000000000000000000202020202020202020202020202020202020303030616170000000000000000000000000000000000000000000000000000000000000000000000000303030404041816000000000000000000000000000000000000010101010101010101010101010101010101010101040405181700000000000000000000000000000000000000000000020202020202020202020202020202020202050614170000000000000000000000000000000000000000000202020202020202020202020202020203030306071516000000000000000000000000000000000000000000000000000000000000000000000303030404040708181400000000000000000000000000000000000000000000010101010101010101010101010101040404050814150000000000000000000000000000000000000000000202020202020202020202020202020202020405081515000000000000000000000000000000000000000002020202020202020202020202020202020202050508161400000000000000000000000000000000000000000000000000000000000000000000000003030306060819120000000000000000000000000001010101010101010101010101010101010101010101040404060606091d0f0000000000000000000000000000000202020202020202020202020202020202020202020202040404071b100000000000000000000000000000000002020202020202020202020202020202020202020202020202051a100000000000000000000000000000000000000000000000000000000000000000000000000000000000031a0f0000000000000000000000000001010101010101010101010101010101010101010101010101010101011d0d000000000000000000000202020202020202020202020202020202020202020202020202020202020202200a00000000000000020202020202020202020202020202020202020202020202020202020202020202020223060000000000000000000000000000000000000000000000000000000000000000000000000000000000002a00)
  | 2,5 => (0,86,248,0xa0b021f00000000000000000000000000000000000000000000000007080b1014051e0000000000000000000000000000000000000000000000040507081014061f0000000000000000000000000000000000000000000002020505060d1107200000000000000000000000000000000000000000000202030303070b0f082100000000000000000000000000000000000000000000030304070b0f140a210000000000000000000000000000000000000101010101010404080c120b220000000000000000000000000000000000020202020202020202060a0f0c230000000000000000000000000000000202020202020202020206090a0e0e23000000000000000000000000000000000000000000000000000407080c0e240000000000000000000000000000000001010101010101010405070b100d2400000000000000000000000000000002020202020202020505090e10140e2300000000000000000000000000000002020202020202030303070c0e120e240000000000000000000000000000000000000000000003030406090a0e0c250000000000000000000000000000000000010101010101040407080c0e0c250000000000000000000000000000000000020202020202020205060a0c0c26000000000000000000000000000000000002020202020202030508080a0c2600000000000000000000000000000000000000000000030306060808080e2500000000000000000000000000000001010101010101010104040606060e2600000000000000000000000000000000000202020202020202040404070c260000000000000000000000000000000000020202020202020202050e140c250000000000000000000000000000000000000000000000000c12151b1e0e23000000000000000000000000000000010101010101010101070d13191c0e24000000000000000000000000000000000002020202020202050b0e14170c2500000000000000000000000000000000000002020202020203090c12150b26000000000000000000000000000000000000000000000004070a0d13160c2600000000000000000000000000000000000001010101010405080b11140b270000000000000000000000000000000000000202020202020505060c0f0b2800000000000000000000000000000000000202020202030303060a0d100c280000000000000000000000000000000000000000000003030304080b0e0a29000000000000000000000000000000000000000101010101040508090c0a29000000000000000000000000000000000002020202020205060609090a0c28000000000000000000000000000000000000020202020203060707070b0b29000000000000000000000000000000000000000000000004040707080b0b2a000000000000000000000000000000000001010101010405050508090d0c2a000000000000000000000000000000000000020202020205050606060a0b2b0000000000000000000000000000000000020202020303030606060a0d0c2b00000000000000000000000000000000000000030303040404080b0c100e2a000000000000000000000000000000010101010101010404050508090d0e2b000000000000000000000000000000000002020202020205050606060a0c2b0000000000000000000000000000000000020202030303060606090d100c2a000000000000000000000000000000000003030304040407080c0f10140e28000000000000000000000000000000010101010104040405080c0d10140e2900000000000000000000000000000000000202020202020405090c0d110c2a00000000000000000000000000000000000202020202020206090a0e140c2a0000000000000000000000000000000000000000000000000407080c110c2b00000000000000000000000000000000000101010101010405070a0a0e0c2b00000000000000000000000000000002020202020202050508080b0f140e2a0000000000000000000000000000000202020202020303030606060a0f0e2b0000000000000000000000000000000000000000030303040404080d100d2b000000000000000000000000000000010101010101040405070a0a0d0e0e2a0000000000000000000000020202020202020202050508080a0c0e1214122800000000000000000000000000020202020202030303060606090a0e10102900000000000000000000000000000000000003030304040407080b0e10122900000000000000000001010101010101010101040404050609090c0c0e14280000000000020202020202020202020202020204040707070a0a0c0c0c1826020202020202020202020202020202020205050508080a0a0a0d1016191d23000000000000000000000000000000000003030306060808080b0e14171b240000000001010101010101010101010101010101040404060606090f12192500000000000202020202020202020202020202020202040404070a101318250000000000000000000202020202020202020202020202020202050b0e1426000000000000000000000000000000000000000000000000000000060910260000000000000000000000010101010101010101010101010104070a0d1225000000000000000000000000000202020202020202020202020205080b102600000000000000000000000000000000020202020202020203030306090d2600000000000000000000000000000000000000000000030303040404070c2500000000000000000000000000000001010101010101010404040505050e2300000000000000000000000000000002020202020202020202020505060e2400000000000000000000000000000000020202020202030303030306070d2400000000000000000000000000000000000000000303030304040407080c2300000000000000000000000000000001010101010104040405050508090e21000000000000000000000002020202020202020202050505060606090a121e000000000000000000000000000202020202020202030303060606070a101f000000000000000000000000000000000000000003030303040406070a101f000000000000000000000001010101010101010101010404040406070a121e000000000000000000020202020202020202020202020204040407070a141c000000000002020202020202020202020202020202020205050508080a1819000000000000000000000000000000000000030303030606060808080b1d1500000101010101010101010101010101010101010101040404060606091b16000000000000000202020202020202020202020202020202020202040416180000000000000000000000020202020202020202020202020202020202121a0000000000000000000000000000000000000000000000000000000000101c00000000000000000000000000000101010101010101010101010101010f1e00000000000000000000000000000000000202020202020202020202020c200000000000000000000000000000000000000000000202020202020202082200000000000000000000000000000000000000000000000000000000000624)
  | 2,6 => (36,120,128,0x1e014c0000000000000000000015192328044b0000000000000000000f13171e23054c00000000000000000a0e12161b21064d00000000000008080c1014181c22084d00000000000606060a0e0e12161c094e00000003060606090c0c0f13171c0b4e0303040404070a0a0c101417181c0e4d0101040405050808080c1014161a0e4e00000205050606060a0e1013161a0c4e000003060606090a0e1112161d220c4d04040407080c0f1014191d2224280e4b04040405060a0d0e1215191e20240e4c0000000404080b0c1013171b1e220b4d0000000006090a0e0e1217191d220a4d000000000007080c0c0f13171a1e094e0000000005070a0a0a0e1215161a0a4e000000000808080c101114161a1c0a4d000000000006060a0e0e11121618094e000000000404080c0c0e101216180a4e00000005070a0a0c0e0f111414160b4d050508080a0c0c0f0f12121414140e4b0303060606090a0d0d10101212120e4c0000000407080b0b0e0e101010130b4c0000000009090c0c0c0e0e1114170a4b000000070a0a0c0c0c12151b242a0b4908080a0a0a0d101619252b2e34370e4606060808080b0e141720262c32350e47000000060606090f121e24272d300b48000000000004070a10191f25282e0949000000000002050b141a2023292f094900000000000000000c12151b1e2a094a0000000000000001070d13191c22074b00000000000000050b0e14171d20074b0000000000000003090c12151b1e074c00000000000000070a0d13161c1f074c000000000005080b1114171a2023094b00000000000505060c0f15181e21094c00000000000000000a0d1013191c064d0000000000000000000e11141a1d054d000000000000000000000c0f1518044e00000000000000000009090a1013054e0000000000000000000a0d111417054d000000000000000000000a0e1114044e00000000000000000008090d1013054e000000000000000006090a0d0e11064d00000000000607070a0b0b0e0e0f094b0000000000040707080b0c0c0c10094c000000000000000509090c0c0d10074d00000000000000090a0a0a0d0e12074d0000000000000006070a0b0b0b0f074e0000000000000007080b0b0b0f12074e000000000005080909090d101115094d000000000002060609090a0d0e12094e0000000000060607070a0b0b0b0f094e0000000404070708080b0b0e12150b4d04050505080809090b0d111415190e4b0205050606060909090a0e1112160e4c00000006060707070a0b0b0e0f130b4c00000000070707080b0b0c0c0c100a4b000000050809090c0c0c0f1216190b49060909090a0a0d0e111216191a1e0e46060707070a0a0b0e0f1216171a1e0e470000000708080a0b0e0f1316171b0b48000000000808080b0c101314181e0a4800000000000606090a0e1112161a094900000000060607090b0c101314180a4900000000060608090c101114181e0a480000000000040606060a0d0e121809490000000002040404070b0c0f13180a490000000202020206090a0e1111150b48000000000407080c0c0f1215191e0e46010101010405070a0a0d0d1014190e470000020205050808080b0b0b0f140c47000003030606060909090c1015180c4603030404060707070b0f121215160e440101040404050505090d0d1011140e45000000020202050506080b0b0d0e0b47000000000003030303060609090909490000000000000303030404040707084b0000000000000000010104040405064d0000000000000000000202020202054f0000000000000000000002020202045100000000000000000000000000000153)
  | 2,7 => (155,156,24,0xf019f)
  | 3,1 => (0,17,408,0x1600000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101011701000000000000000000000000000000000000000000000000000202020202020202020202020202020202020202020202021802000000000000000000000000000000000000000000000000000303030303030303030303030303030303030303030303031803000000000000000000000000000000000000000000000000000003030303030303030303030303030303030303030303031704000000000000000000000000000000000000000000000000000404040404040404040404040404040404040404040404041804000000000000000000000000000000000000000000000000000404040404040404040404040404040404040404040404051805000000000000000000000000000000000000000000000000000003030303030303030303030303030303030303030303051706000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004061806000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101051a07000000000000000000000000000000000000000000020202020202020202020202020202020202020202020202020202061c07000000000000000000000000000000000003030303030303030303030303030303030303030303030303030303030306062006000000000000000000000000000003030303030303030303030303030303030303030303030303030303030303030303032307000000000000000000000404040404040404040404040404040404040404040404040404040404040404040404040404042707000000000000000404040404040404040404040404040404040404040404040404040404040404040404040404040404042a06000000000003030303030303030303030303030303030303030303030303030303030303030303030303030303030303032c04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100)
  | 3,2 => (0,33,408,0xc00000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010d01000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202020202020e02000000000000000000000000000000000000000000000000000000000000000000000303030303030303030303030303030f0300000000000000000000000000000000000000000000000000000000000000000003030303030303030303030303030303100400000000000000000000000000000000000000000000000000000000000000000404040404040404040404040404040404110500000000000000000000000000000000000000000000000000000000000004040404040404040404040404040404040405130500000000000000000000000000000000000000000000000000000000000303030303030303030303030303030303030306140600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006150700000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010105160800000000000000000000000000000000000000000000000000020202020202020202020202020202020202020202020208180800000000000000000000000000000000000000000000000000030303030303030303030303030303030303030303030307180900000000000000000000000000000000000000000000000000000003030303030303030303030303030303030303030404160a00000000000000000000000000000000000000000000000000000004040404040404040404040404040404040404040509160a00000000000000000000000000000000000000000000000000000004040404040404040404040404040404040404050506160b00000000000000000000000000000000000000000000000000000003030303030303030303030303030303030305060609160b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000040606060a0a180a00000000000000000000000000000000000000000000000000010101010101010101010101010101010101010507070707180b00000000000000000000000000000000000000000000000000000002020202020202020202020202020202020206070708160c00000000000000000000000000000000000000000000000000000003030303030303030303030303030303030306060809160c00000000000000000000000000000000000000000000000000000003030303030303030303030303030303030303030709160d00000000000000000000000000000000000000000000000000000004040404040404040404040404040404040404040709160d0000000000000000000000000000000000000000000000000004040404040404040404040404040404040404040404080a180c00000000000000000000000000000000000000000000000000030303030303030303030303030303030303030303030509180d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040408190d000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010505091c0c000000000000000000000000000000000000020202020202020202020202020202020202020202020202020202060609091f0a00000000000000000000000000000000000303030303030303030303030303030303030303030303030303030303030606200b00000000000000000000000000000303030303030303030303030303030303030303030303030303030303030303030303230b00000000000000000000040404040404040404040404040404040404040404040404040404040404040404040404040404270a000000000000000404040404040404040404040404040404040404040404040404040404040404040404040404040404042a08000000000003030303030303030303030303030303030303030303030303030303030303030303030303030303030303032c05000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100)
  | 3,3 => (0,65,392,0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010105010000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202060200000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030703000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030308040000000000000000000000000000000000000000000000000000000000000000000000000000040404040404040404090500000000000000000000000000000000000000000000000000000000000000000000000000040404040404040404040a0600000000000000000000000000000000000000000000000000000000000000000000000303030303030303030303060c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070d0700000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101070d0800000000000000000000000000000000000000000000000000000000000000000000020202020202020202020202060d0900000000000000000000000000000000000000000000000000000000000000000000000303030303030303030303030c0a000000000000000000000000000000000000000000000000000000000000000000000303030303030303030303040a0d0a00000000000000000000000000000000000000000000000000000000000000000000040404040404040404040405090d0b00000000000000000000000000000000000000000000000000000000000000000000040404040404040404040405060d0c00000000000000000000000000000000000000000000000000000000000000000000000303030303030303030306070c0d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006070c0d0d00000000000000000000000000000000000000000000000000000000000000000000000101010101010101010508090c0e00000000000000000000000000000000000000000000000000000000000000000000000202020202020202020208090c0f000000000000000000000000000000000000000000000000000000000000000000000303030303030303030307090c0d0f00000000000000000000000000000000000000000000000000000000000000000000000003030303030303040409090b100000000000000000000000000000000000000000000000000000000000000000000000000404040404040405090a0e0b10000000000000000000000000000000000000000000000000000000000000000000000404040404040505060a0b0e0f0d0f00000000000000000000000000000000000000000000000000000000000000000000030303030303050606090b0b0c0d1000000000000000000000000000000000000000000000000000000000000000000000000000000000040606060a0a0d0d11000000000000000000000000000000000000000000000000000000000000000000000001010101010105070707070d0c120000000000000000000000000000000000000000000000000000000000000000000202020202020202060707080c0f0e12000000000000000000000000000000000000000000000000000000000000000003030303030303030303060608090f0f13000000000000000000000000000000000000000000000000000000000000000303030303030303030303030307090d1014000000000000000000000000000000000000000000000000000000000004040404040404040404040404040407090f1214000000000000000000000000000000000000000000000000000000000404040404040404040404040404040404040a1315000000000000000000000000000000000000000000000000000003030303030303030303030303030303030303090d151500000000000000000000000000000000000000000000000000000000000000000000000000000000000000060a0c1218140000000000000000000000000000000000000000000000010101010101010101010101010101010101010105070b111815000000000000000000000000000000000000000000000000000202020202020202020202020202020202020206060c1616000000000000000000000000000000000000000000000000000000030303030303030303030303030303030303090f1416000000000000000000000000000000000000000000000000000000000303030303030303030303030303040404080c1317000000000000000000000000000000000000000000000000000000040404040404040404040404040404040505090914170000000000000000000000000000000000000000000000000000000404040404040404040404040505050506060e1214160000000000000000000000000000000000000000000000000000000003030303030303030303030505060606070b0f13170000000000000000000000000000000000000000000000000000000000000000000000000000040406060707080b0c14170000000000000000000000000000000000000000000000000000010101010101010101010101050507070808090f1215160000000000000000000000000000000000000000000000020202020202020202020202020206060808090c0f0f13131814000000000000000000000000000000000000000000000003030303030303030303030303030303060609090c0c101018150000000000000000000000000000000000000000000000000003030303030303030303030303030303070909090d0d1616000000000000000000000000000000000000000000000000000000040404040404040404040404040404080a0a0a0a141600000000000000000000000000000000000000000000000000000004040404040404040404040404050505090a0a0b14170000000000000000000000000000000000000000000000000000030303030303030303030303030505060609090b0c1517000000000000000000000000000000000000000000000000000000000000000000000000000404060606060a0a0c0d14160000000000000000000000000000000000000000000000000000000001010101010101010101010505070707070b0d13170000000000000000000000000000000000000000000000000000000202020202020202020202020206060707070b0d14170000000000000000000000000000000000000000000000000000030303030303030303030303030306060608080b0d15160000000000000000000000000000000000000000000000030303030303030303030303030303030307070808080c0e1814000000000000000000000000000000000000000000000004040404040404040404040404040404040404070707090d1815000000000000000000000000000000000000000000000000040404040404040404040404040404040404040406080c1715000000000000000000000000000000000000000000000003030303030303030303030303030303030303030307070b1814000000000000000000000000000000000000000000000000000000000000000000000000000000000004040408080c1c120000000000000000000000000000000001010101010101010101010101010101010101010101010105050509090c0c1f0f00000000000000000000000000000000020202020202020202020202020202020202020202020202020202060609091f10000000000000000000000000000000030303030303030303030303030303030303030303030303030303030303060620100000000000000000000000000303030303030303030303030303030303030303030303030303030303030303030303230f0000000000000000040404040404040404040404040404040404040404040404040404040404040404040404040404270d00000000000404040404040404040404040404040404040404040404040404040404040404040404040404040404042a0a00000003030303030303030303030303030303030303030303030303030303030303030303030303030303030303032c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f02)
  | 3,4 => (2,101,208,0xf120216000000000000000000000000000000000000000a0e0f12150515000000000000000000000000000000000000060a0b0e0f12061600000000000000000000000000000000000606090b0b0c13071700000000000000000000000000000000040606060a0a0d130818000000000000000000000000000000010105070707070d1209190000000000000000000000000002020202060707080c0f160b19000000000000000000000000030303030303060608090f160c1a000000000000000000000003030303030303030307090d140d1b0000000000000000000000000404040404040404040709100c1c000000000000000000000004040404040404040404040b160d1c000000000000000000000000030303030303030303030a110c1d0000000000000000000000000000000000000000000007100c1e000000000000000000000001010101010101010101070d130d1e000000000000000000000000000202020202020202060c100b1f000000000000000000000000000303030303030303090d0f0b1f00000000000000000000000303030303030304080a0e161c0d1e00000000000000000000000004040404040405050909151b0c1f0000000000000000000000000404040404040506060610160c20000000000000000000000000030303030303060606070d130c210000000000000000000000000000000000060707080c12180c21000000000000000000000000010101010105070708090f150c22000000000000000000000000020202020202060608090e120c2300000000000000000000000303030303030303090a0b0e0f0d2300000000000000000000000000030303040404080a0a0b0c0b240000000000000000000000000004040404050509090c0d150b24000000000000000000000004040505050506060c0d12191e0d23000000000000000000000000000505060606070b0d0f161b0b2400000000000000000000000000000406060707080b0f12170a2500000000000000000000000000010505070708080d0f14150b2500000000000000000000000000000202060608080a0e11120a26000000000000000000000000000303030306060a0b1112180b260000000000000000000000030303030303090a0e12151b1e0d250000000000000000000000000000040404080b0b1012181b0a260000000000000000000000000000000405090b0d12131818092600000000000000000000000000000606060c0d1015151d210a2500000000000000000000000607070b0d0d1212191d1e21220d230000000000000000000000000707080c0d1113161a1b1e1f0c24000000000000000000000000060609090d0e121317181b1c0c250000000000000000000000000303090a0a0f0f10141518190c2600000000000000000000000004080a0a0d0f1010131515160c26000000000000000000000000050509090a0e0f10101414170c27000000000000000000000000050506060b0b0c10111111170c280000000000000000000000060606070b0c0c0f11111216190d28000000000000000000000000000606080a0c0c10101213170b2900000000000000000000000000070707090d0d0d111113190b290000000000000000000000060707080c0d0d0e0e1215191c0d28000000000000000000000000060608080c0c0e0e0e14161c0c290000000000000000000000000303070709090d0d0d13161a0c2a000000000000000000000004040404080a0a0a0a1014161c0d2a00000000000000000000000004050505090a0a0b0e1011170c2b0000000000000000000000030505060609090b0b0e1014180d2b000000000000000000000404060606060a0a0b0d1114161c0f2a0000000000000000010101010505070707070a0c0c0f1117102b0000000000000002020202020206060707070b0b0c0c0c12112b0000000003030303030303030306060608080b0b0b0f1519142a0303030303030303030303030307070808080c0e14181a201828040404040404040404040404040404070707090d1315191f182900000404040404040404040404040404040406080e12141a162a00000000000303030303030303030303030303090d0f151d132a00000000000000000000000000000000000000060a0c1218122b0000000000010101010101010101010101010507090d0d13132b000000000000020202020202020202020206060a0a0e141a122a000000000000000303030303030303030303030707070d13112b0000000000000303030303030303030404040404040a1014122b00000000000000000004040404040404050505090d0d11110f2a00000000000004040404050505050506060a0a0e0e121a1e1228000000000000000003030505050606060607070a0b0b131710290000000000000000000404040606060707070708081014181029000000000000010101010505050707080808090d101114151228000000000202020202020606080809090a0d0e1112151b1e14260303030303030303070709090a0a0b0e0f1215181b1b1f1f1823030303030303030304040408080a0a0b0b0c121518181c1c18240000040404040404040404050508090b0b0c0f12121516191625000000000004040505050505050609090b0c0f0f1212161613250000000000000000050506060606060609090c0c0f0f131310260000000000000000040606060606060606060a0c0c0c10101026000000000000010505050707070707070707070b0d0d0d0d122500000000000000000202060606070707070808080c0d0d0e102600000000000000000000030306060606080809090c0c0e0f0e2600000000000000000003030303030707090909090d0d0f100f25000000000000040404040404040408080a0a0a0a0e0e101112230000000000000000040404040404050509090a0a0b0b0f111024000000000000000003030303030505050609090b0b0b0f11102400000000000000000000000404040606060a0a0a0b0b0f11122300000000010101010101010505050707070a0a0a0c0c0f11142102020202020202020202060606070707070b0b0c0c0c1012181e030303030303030303030303030606060608080b0b0b0d11181f000003030303030303030303030303030307070708080a0c1620000000000000040404040404040404040404040404070707122200000000000000000404040404040404040404040404040410240000000000000000000303030303030303030303030303030f260000000000000000000000000000000000000000000000000c280000000000000000000000000000010101010101010101010a2a000000000000000000000000000000020202020202020202092c000000000000000000000000000000000003030303030303072e000000000000000000000000000000000000030303030303063000000000000000000000000000000000000000040404040405320000000000000000000000000000000000000000000004040234)
  | 3,5 => (56,150,120,0x2b014200000000000000000023282b32044100000000000000001d22252b32054200000000000000171b1f25293006430000000000001215171d22252c07440000000010121215191d20273209440000000d0d111112181a1f262d0a4500000b0d0d0e0e1115191c232a0b4608080c0c0e0e0e14161a20252c0d46000009090d0d0d1214151b21280b4700000a0a0a0a0f1214181c1f260b47090a0a0b0e0f1115181a2027320d460000090b0b0e101013151b222d0b470000000a0a0b0d0f10101017220a48000007070a0c0c0f0f0f151c230b4800000007070b0b0c0c0c1219200a490000060608080b0b0b0f151c250b49030307070808080c0e151e262c0d4800000004070707090d141b21270a4900000000040406080f181e242809490000000303030a131b1d2327290a480000000710161c2224282e363c0d46000001070d13171d212329353b0b47000000060c1012181c1e2630360a4800000003090d0f15191b232b310a49000000080a0c1216181e262e380a490000000509090f13151b2129330a4a0000000606060c1012161622280a4b00000000070b0d0f1313192329094b0000000000080c0c1010141e24084c000000000809090d0d0d171d27094c00000008090a0a0a141a202c320a4b000000070a0a0a0b11171d252b0a4c000000040a0b0b0c10161c22280a4d000000090b0b0c0d13191d23290a4d000000060a0a0c0d1215161c220a4e00000607070b0e0f1213191f230b4e070708080e0e0f10161b1c1f200d4d000000000c0d0f101318191c1d094e0000000000000e101516191a1e074e0000000000001213151617272f074d0000000012121314202830373c094b00000000111114151d24293035094c00000000000000151a21262d32064d00000000000000001d22272e33054d0000000000000000001e20272c044e00000000000000001b1d23262b054e00000000000000001d2224292a054d0000000000000000001f212627044e00000000000000001c1e232427054e000000000000001a1f20242d33064d00000000161a1d1e272d33393c094b0000000016171d1e242a2d3336094c0000000000001d21262a2d3336074c0000000000002326282d2e3333074b000000002124282b2f30343c4009491e2125282a2c3131383c3d40410d460000222326292b2e35393a3d3e0b470000001f2226272b323437383b0a480000001c1f2324282f303334380a490000001c1f2125292c303134350a4900000017191c1e25292a2d2e320a4a0000001418191d222527292b2f0a4b00000000191a1e222326282b2c094b00000000001a1b1f2023252829084c0000000017171c1c1d21222526094c00000017171a1c1d1d202222230a4b0000001616171b1c1d1d2121240a4c00000013131818191d1e1e1e240a4d000000141819191c1e1e1f23260a4d00000013151719191d1d1f20240a4e000013131416191a1a1e1e20260b4e0f10101515161a1b1b1b2126290d4d000000141516191a1b1b2023270a4e000000001516171a1a1d202125094e000000151717171b1d1e2123290a4d12141616181c1c1e1f23262a2d0d4b000013131818191c1e1f25272d0b4c00000014171719191d1e24272b0a4d00001314141818191b1f24272d0b4d000000131315151819191f21270a4e0000101014141518181c2025290b4e0d0f1111131515171b2024272d0d4d00000e1010141414161c2022280b4e00000b0f11111111171a1c1d230b4e0a0c101010101517181c1f23270d4d00000b0d0d0d0d121516191b1e0b4f000000080c0d0d0e11121316170a510000000009090c0c0e0e11121309530000000000000909090d0d0d0f0755000000000000000808090a0a0a06570000000000000000050508090a055900000000000000000005050506045b00000000000000000000000004015d)
  | 3,6 => (205,206,24,0x21019f)
  | 4,1 => (0,33,360,0xc00000000000000000000000000000000000000000000000000000000000000010101010101010101010101010d01000000000000000000000000000000000000000000000000000000000002020202020202020202020202020e02000000000000000000000000000000000000000000000000000000000003030303030303030303030303030e03000000000000000000000000000000000000000000000000000000000004040404040404040404040404040e04000000000000000000000000000000000000000000000000000000000000040404040404040404040404040d05000000000000000000000000000000000000000000000000000000000005050505050505050505050505050e05000000000000000000000000000000000000000000000000000000000006060606060606060606060606060e06000000000000000000000000000000000000000000000000000000000606060606060606060606060606070f0700000000000000000000000000000000000000000000000000000007070707070707070707070707070707100800000000000000000000000000000000000000000000000000070707070707070707070707070707070808120800000000000000000000000000000000000000000000000006060606060606060606060606060606060809130900000000000000000000000000000000000000000000000007070707070707070707070707070707070709130a0000000000000000000000000000000000000000000000000707070707070707070707070707070708080a130a00000000000000000000000000000000000000000000000606060606060606060606060606060606080909140b00000000000000000000000000000000000000000004040404040404040404040404040404040407090a0a160b0000000000000000000000000000000000000000000000000000000000000000000000000005080a0a0a0a190a000000000000000000000000000000000000000001010101010101010101010101010101010106090b0b0b170b000000000000000000000000000000000000000002020202020202020202020202020202020202070a0b0b170c000000000000000000000000000000000000000003030303030303030303030303030303030303080a0a0c170c0000000000000000000000000000000000000000000404040404040404040404040404040404040408080b160d0000000000000000000000000000000000000000040404040404040404040404040404040404040404090c170d000000000000000000000000000000000000000000050505050505050505050505050505050505050a0c0c160c00000000000000000000000000000000000000000000060606060606060606060606060606060606060a0a150d0000000000000000000000000000000000000000000000060606060606060606060606060606060606060b140d00000000000000000000000000000000000000000707070707070707070707070707070707070707070b0b170c000000000000000000000000000000000007070707070707070707070707070707070707070707070a0a0a1a0a000000000000000000000000000000000606060606060606060606060606060606060606060606060606061b0b000000000000000000000000000707070707070707070707070707070707070707070707070707070707071e0b00000000000000000007070707070707070707070707070707070707070707070707070707070707070707220a000000000000000606060606060606060606060606060606060606060606060606060606060606060606062408000000040404040404040404040404040404040404040404040404040404040404040404040404040404042805000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b00)
  | 4,2 => (0,64,352,0x1010100000000000000000000000000000000000000000000000000000000000000000000000000000000020202020000000000000000000000000000000000000000000000000000000000000000000000000000000303030303000000000000000000000000000000000000000000000000000000000000000000000000000004040404040400000000000000000000000000000000000000000000000000000000000000000000000000040404040405050000000000000000000000000000000000000000000000000000000000000000000000000505050505050606000000000000000000000000000000000000000000000000000000000000000000000606060606060606080600000000000000000000000000000000000000000000000000000000000000000006060606060606060709070000000000000000000000000000000000000000000000000000000000000000070707070707070707080a080000000000000000000000000000000000000000000000000000000000000007070707070707070707080b090000000000000000000000000000000000000000000000000000000000000606060606060606060606090c0a00000000000000000000000000000000000000000000000000000000070707070707070707070707090a0e0a00000000000000000000000000000000000000000000000000000000070707070707070707070707080b0e0b00000000000000000000000000000000000000000000000000000000060606060606060606060606090b0e0c00000000000000000000000000000000000000000000000000000000000404040404040404040404090a0d0d000000000000000000000000000000000000000000000000000000000000000000000000000000080b0d0e0d000000000000000000000000000000000000000000000000000000000101010101010101010101060b0c0e0e000000000000000000000000000000000000000000000000000000000000020202020202020202020a0d0c0f000000000000000000000000000000000000000000000000000000000000030303030303030303080d0e0c0f000000000000000000000000000000000000000000000000000000000000040404040404040404040c0e0c100000000000000000000000000000000000000000000000000000000000000404040404040405050a0e0e0c1000000000000000000000000000000000000000000000000000000000050505050505050506060e0f0f0f0e0f00000000000000000000000000000000000000000000000000000000060606060606060606070c0f10100e100000000000000000000000000000000000000000000000000000000006060606060606070707080e10100e110000000000000000000000000000000000000000000000000000000000070707070707070808080c0f0f0d120000000000000000000000000000000000000000000000000000000007070707070708080808080d0d120e120000000000000000000000000000000000000000000000000000000006060606060608090909090909110e130000000000000000000000000000000000000000000000000000000000000707070707090a0a0a0a0a0f0c1400000000000000000000000000000000000000000000000000000000000007070708080a0a0a0a0b0b130c140000000000000000000000000000000000000000000000000000000000000606060809090b0b0b0b0c110c15000000000000000000000000000000000000000000000000000000000000040407090a0a0b0b0c0c0d130c1500000000000000000000000000000000000000000000000000000000000005080a0a0a0a0c0c0d1114140f140000000000000000000000000000000000000000000000000000010101010106090b0b0b0b0d0d0d121210150000000000000000000000000000000000000000000000000002020202020202070a0b0b0c0c0d0d0e0e11160000000000000000000000000000000000000000000000030303030303030303080a0a0c0c0c0c0e0f14131600000000000000000000000000000000000000000000000404040404040404040408080b0d0d0d0d0f10131700000000000000000000000000000000000000000000000004040404040404040404090c0d0d0d0e101412170000000000000000000000000000000000000000000000050505050505050505050a0c0c0c0e0e1013151316000000000000000000000000000000000000000000000006060606060606060606060a0a0d0d0d0f0f11131700000000000000000000000000000000000000000000000606060606060606060606060b0d0d0e0e10131317000000000000000000000000000000000000000007070707070707070707070707070b0b0c0e0f0f141416160000000000000000000000000000000000070707070707070707070707070707070a0a0a0f101014141419140000000000000000000000000000000000000000060606060606060606060606060606060b0e101010101615000000000000000000000000000000000000000007070707070707070707070707070707070c0f1111111616000000000000000000000000000000000000000707070707070707070707070707070708080d10111112171600000000000000000000000000000000000000000606060606060606060606060606060808090e101012161700000000000000000000000000000000000000040404040404040404040404040404070709090e0e111217170000000000000000000000000000000000000000000000000000000000000000050508080a0a0f111113161600000000000000000000000000000000000000000001010101010101010101010101060609090b0f0f121517000000000000000000000000000000000000000000000000000202020202020202020207070a0a0b0e111117000000000000000000000000000000000000000000000000000303030303030303030308080a0a0a0f121116000000000000000000000000000000000000000000000004040404040404040404040808080b0b10121213140000000000000000000000000000000000000000000000040404040404040404040404040409090c1010131500000000000000000000000000000000000000000000000505050505050505050505050505050a0a0c0e131500000000000000000000000000000000000000000000000606060606060606060606060606060a0a0a0f131400000000000000000000000000000000000000060606060606060606060606060606060606060b0b0f0f17120000000000000000000000000000000007070707070707070707070707070707070707070b0b0b0e0e0e1a0f0000000000000000000000000000000007070707070707070707070707070707070707070707070a0a0a1a100000000000000000000000000000000606060606060606060606060606060606060606060606060606061b100000000000000000000000000707070707070707070707070707070707070707070707070707070707071e0f000000000000000007070707070707070707070707070707070707070707070707070707070707070707220d000000000000060606060606060606060606060606060606060606060606060606060606060606060606240a00000404040404040404040404040404040404040404040404040404040404040404040404040404040428060000000000000000000000000000000000000000000000000000000000000000000000000000000000002a01)
  | 4,3 => (1,92,216,0x12011c0000000000000000000000000000000000000000000012131b031c00000000000000000000000000000000000000000010121319041d00000000000000000000000000000000000000001010111315051e0000000000000000000000000000000000000c0f0f1214151b071e000000000000000000000000000000000008080d0d12131519081f0000000000000000000000000000000909090909111314151d0a1f000000000000000000000000090a0a0a0a0a0f1313151b1d1e0d1e000000000000000000000008080a0a0a0a0b0b131314171b1c0e1f00000000000000000000000809090b0b0b0b0c1112141517180e20000000000000000000000000090a0a0b0b0c0c0d13131516190d210000000000000000000000080a0a0a0a0c0c0d11131417191f0e21000000000000000000000006090b0b0b0b0d0d0d121217181b0e22000000000000000000000000000a0b0b0c0c0d0d0e0e16181b0c23000000000000000000000000000a0a0c0c0c0c0e0f1416191f0c230000000000000000000000000008080b0d0d0d0d0f1015181b0c240000000000000000000000000004090c0d0d0d0e1014171a1d0c24000000000000000000000005050a0c0c0c0e0e1013151920220e2300000000000000000000000606060a0a0d0d0d0f0f11181c1e0e24000000000000000000000000000006060b0d0d0e0e10171b1d0b25000000000000000000000000000000070b0b0c0e0f13191c1f0a250000000000000000000000000000000007070a0a0a1015171b092600000000000000000000000000000006060606060e11131b210a260000000000000000000000000000000707070c1112171c21220a25000000000000000000000000000000000707080d1013181d1e0926000000000000000000000000000000060609090e1314181e220a26000000000000000000000000000004090a0a121414191e22220b25000000000000000000000000080a0a101315151a1a1e2323230e230000000000000000000000010609090c11141516161e1f1f1f0e240000000000000000000000000207070c0d121616171c1f20200d250000000000000000000000000303030b0d0d151717181e20200d260000000000000000000000040404090c0c131616181c1f1f220e260000000000000000000000050505050a0a0f141418181d1d220e2700000000000000000000000000060606060e101017171919210c28000000000000000000000000000607070c0f0f151518181f220c2800000000000000000000000000070708080d0d111116161b210c29000000000000000000000000000808080909111212121a1f200c290000000000000000000000080909090a0f111213181a1e20250e2800000000000000000000000909090a0a0b0f101314181a1c240e2900000000000000000000000000000a0a0b0b0c121314181b200b2a0000000000000000000000000000000b0b0c10121214171a220a2a000000000000000000000000000000000c0c0c10101313131b092b0000000000000000000000000000000c0c0c0c0c111111191e0a2b0000000000000000000000000000000d0d0d0d0d0d151a1d250a2a000000000000000000000000000000000e0e0e0e0e1316161e092b0000000000000000000000000000000e0e0e0e0f0f14141c210a2b00000000000000000000000000000d0f0f0f0f1010181d1f250b2a00000000000000000000000e0e0f1010101116191d1f2326260e2800000000000000000000000e0e0e101011111216171d1f24240e290000000000000000000000000c0f0f0f1111121213191d1e200d2a00000000000000000000000a0d0f10101012121317191a1e200e2a0000000000000000000000060b0b1010101012121317171a1c0e2b000000000000000000070707070c0c11111111131313171818102b000000000000070707080808080d1011111212131314141e23132a00000000000006060608080909090e10101212121214151a1f132b0000000000000000070709090a0a0e0e111313131315161a1b112b000000000000000008080a0a0a0a0f0f121313141416171f23112a0000000000000909090b0b0b0b0f1212141415171b1d1f22241328000000000000090a0a0a0a0b0b0b10101313141517191b1e2013290000000000000a0a0a0a0a0a0a0c0c111113131515171a1a1c13290000000000000b0b0b0b0b0b0b0d0d11111414141616181e2113280000000a0a0b0b0b0c0c0c0c0d0d1013131515171a1d1d22221626080a0a0a0c0c0c0c0c0c0c11111314141618181d1e1e22222219230000000000000d0d0d0d0d0d0d111111141414191a1a1e1e1e13240000000000000000000d0d0d0d0d0d0d1010101516161a1a1a1025000000000000000000000c0c0c0c0c0c0c0c0c1114161616160f2500000000000000000000000d0d0d0d0d0d0d0d0d12151717170e26000000000000000000000b0d0d0d0d0d0d0d0e0e13161717180f26000000000000000000000b0b0c0c0c0c0e0e0f0f14161818190f250000000000000000000000070a0a0a0a0d0d0f0f10141717190e260000000000000000000006060606060b0b0d0e0f10151517190f260000000000000000000707070707070b0b0e0e10101515181910250000000000000707070707070707070c0c0f0f11111618181a132300000000000006060606060606060608080d0d10101216161913240000000000000000040404040404070707090c0e0f1112151811240000000000000000000000000505050808080d0d101011141711230000000000000000000101010606060909090e0e1010101518102100000000000002020202020707070a0a0a0e0e0e1111161818131e00000000000003030303030303030808080a0a0a0f0f121616131f00000000000000000404040404040404080808080b0d101214111f0000000000000000040404040404040404040909090e0e1012111e0000000000000505050505050505050505050a0a0a0e0e0e13131c000000000606060606060606060606060606060a0a0a0a0f0f151b0000000000000006060606060606060606060606060606060b121d00000000000000000007070707070707070707070707070707101f000000000000000000000707070707070707070707070707070f21000000000000000000000000060606060606060606060606060d23000000000000000000000000000707070707070707070707070c25000000000000000000000000000007070707070707070707070b2700000000000000000000000000000000000006060606060606072900000000000000000000000000000000000000000004040404042b)
  | 4,4 => (45,131,128,0x383c02490000000000000000002e34383b4305480000000000272c3234393b4143440946000000002426282e3233393d41420a47000000202223282c2e2f353b3c3e0b4800001b1c202026282b2c3337383c0c491a1a1c1c1c242627282f3435383c0e491a1a1b1b1c212526282c303135380e4a00001b1b1b1d222326282c2f31340c4b00001c1c1c1e1f2427282b2d2f300c4b0000181b1d1d1f20252628292b2c0c4c0000181d1e1e20212727292a2d370c4c141c1e1e20212527282b2d333c420e4b131a1d1d1f212126262b2c2f383e0e4c000000001f20212222292a2d33390a4d0000000000002223282a2d2f3336084d00000000000000002428292e2f32064e000000000000000024252d2f323a064e0000000000002325292d30363c42084d0000000000000000002b2e32363c054e000000000000000000002f32373a044e0000000000000000002e33363c3f054d0000000000002c2f3237393d4446084b00000000000000002f3335394042064c0000000000000000002d2f333a3c054d0000000000000000292b2d34383a064d0000000000000000002729303436054e000000000000000026282e33353b064e00000000000023252a3032373d40084d0000000000000000002b2f33383c054e000000000000000000002d323438044e0000000000000000002d2f333d43054d000000000000292b2f34393e4344084b00000000000000002b30353a3f40064c00000000000000002b2e31363b3c064c000000000000272a2d3236384044084b0000000026292c3234363b4044440a492227282c323237373c3c404545450e461e2424282e2e333338383c4141410e47000020242a2a2f2f3434383d3d3d0c480000002026292b2b2f30343939390b4900001f1f22272a2b2c2c343535350c490000001d2223282c2c2d323536360b4a00000019212323292d2d2e3236360b4b00001a1f2222252a2c2e2e3335380c4b0000001b202025262a2e2e2f33380b4c00001b1b1c2425262c2d2e2f37380c4c1a1a1c2121242a2a2a2d3537383b0e4b17181b1d1d222626262b3035363b0e4c000000001c1e232525272c3032390a4d000000000000232326282f31363b084d000000000000000024272d2e3137064e000000000000000025272b2e3139064e0000000000002125282a2a31383b084d00000000000000000029292e3338054e000000000000000000002a2e3339044e0000000000000000002a2a323738054d00000000000027282d3234383a3f084b00000000000000002c2e3234363e064c0000000000000000002c2e32353a054d000000000000000028292e30343c064d00000000000000000025292b2d35054e00000000000000002225282a2f34064e0000000000001e2224262b2e3139084d0000000000000000002224272a32054e000000000000000000002323232b044e0000000000000000002121262e33054d0000000000001d1d1f252c32353d084b00000000000000001b1e262b2e36064c00000000000000001c1f2427272f064c000000000000151d2025252a3237084b00000000191e1e2126283035373d0a49171a1a1f2126292e3135373b3e3e0e461318181b1d20272a2e2f35373c3c0e470000141819192126282b313336380c4800001415151d2224282b2f2f34380c4800001515161b1e2024252b2b30320c4900001616171b1c202123292c2e300c4916161717181c1c1d2327282a30320e4815151517171818191f2324262a2e0e490000141516161818191d1f2024250c4b00000010151515161818191c1d200b4d000000000c1111111616161818190a4f00000000000d0d0d0d121212171709510000000000000000000e0e0e0e1305530000000000000000000000000f0f0255)
  | 4,5 => (175,176,24,0x3d019f)
  | 5,1 => (0,62,368,0x301030000000000000000000000000000000000000000000000000000000000000000000000000000000000000404020400000000000000000000000000000000000000000000000000000000000000000000000000000000000505050305000000000000000000000000000000000000000000000000000000000000000000000000000000000505050504060000000000000000000000000000000000000000000000000000000000000000000000000000060606060606060600000000000000000000000000000000000000000000000000000000000000000000000000070707070707070707000000000000000000000000000000000000000000000000000000000000000000000000080808080808080808080000000000000000000000000000000000000000000000000000000000000000000000080808080808080809090900000000000000000000000000000000000000000000000000000000000000000000090909090909090909090a0a00000000000000000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0c0a000000000000000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0b0b0d0b000000000000000000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0c0d0c00000000000000000000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0c0c0c0d000000000000000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0c0d0d0d0d000000000000000000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0d0e0d0e00000000000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0e0c0f000000000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0d0d0d0f0d0f0000000000000000000000000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0e0e0e0b100000000000000000000000000000000000000000000000000000000000000000000d0d0d0d0d0d0e0e0f0f0f0b10000000000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0e0f0f0f0f0f0f0d0f000000000000000000000000000000000000000000000000000000000000000d0d0d0d0d0d0d0f10101010100d1000000000000000000000000000000000000000000000000000000000000000000d0d0d0d0d0e0e10111111110c1100000000000000000000000000000000000000000000000000000000000000000c0c0c0c0c0e0f0f111111110c12000000000000000000000000000000000000000000000000000000000000000a0a0a0a0a0d0f1010121212120d12000000000000000000000000000000000000000000000000000000000000000b0b0b0b0b0b0e1011111212130d1300000000000000000000000000000000000000000000000000000000000000000b0b0b0b0c0c0f11111111130c14000000000000000000000000000000000000000000000000000000000000000a0a0a0a0c0d0d1012121212140d1400000000000000000000000000000000000000000000000000000000000000000008080b0d0e0e11121213130b1500000000000000000000000000000000000000000000000000000000000000000005090c0e0f0f11111314140b150000000000000000000000000000000000000000000000000000000000000000060a0d0f0f0f0f12141414140d14000000000000000000000000000000000000000000000000000000000000000101070b0e10101010131515150d1500000000000000000000000000000000000000000000000000000000000000020202080c0f101011111415150d1600000000000000000000000000000000000000000000000000000000000303030303090d0f0f1112121414160f1600000000000000000000000000000000000000000000000000000000040404040404040a0d0d101212121215101700000000000000000000000000000000000000000000000000000505050505050505050a0a0e111313131316121700000000000000000000000000000000000000000000000505050505050505050505050b0f1213131414161615160000000000000000000000000000000000000000000006060606060606060606060606060c1012121414141416170000000000000000000000000000000000000000070707070707070707070707070707070d10101315151515181700000000000000000000000000000000000000000808080808080808080808080808080d0d111415151515151816000000000000000000000000000000000000000008080808080808080808080808080e121414141414141414181400000000000000000000000000000000000000000909090909090909090909090909090f1212151515151515181500000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0f0f1315151515151516000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a10131314141416161600000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b101012121215151700000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0f0f0f1316151700000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a1014161615160000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b111414141700000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c1111151517000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c1215151316000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d1212141414161400000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d1111111515000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c12161500000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d1212181400000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d11111118120000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f1a0f000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a19100000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b1a100000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b1a0f000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a1c0d0000000000000000000000000808080808080808080808080808080808080808080808080808080808080808200a0000000000000505050505050505050505050505050505050505050505050505050505050505050505050505260600000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00)
  | 5,2 => (0,88,208,0x1c1d021e000000000000000000000000000000000000000000181b1d031f000000000000000000000000000000000000001318191d1d051f000000000000000000000000000000001010171a1d1e1e1e081e0000000000000000000000000000000b0b0b151a1b1e1f1f091f00000000000000000000000000000c0c0c0c12191b1d1f1f0a20000000000000000000000000000d0d0d0d0d0d171b1b1e1e0b2100000000000000000000000d0d0d0d0d0e0e141b1c1c1c210d2100000000000000000000000e0e0e0e0e0e0f0f191c1d1d200d220000000000000000000000000f0f0f0f0f0f10161b1d1d1e0c2300000000000000000000000f0f0f0f10101011191c1c1f220d2300000000000000000000000000101010101011161a1a1f200b240000000000000000000000000010111111111117171e20220b2400000000000000000000000f111212121212121c202023230d2300000000000000000000001010121212121313191e2021210d2400000000000000000000000011111313131314141e1f21220c25000000000000000000000012121213131414151b202022230d2500000000000000000000000000001212141515161e2021230a26000000000000000000000000000000131515161b1f1f212309260000000000000000000000000000141516161c1c202222240a250000000000000000000000000000141414161717212121230a26000000000000000000000000000000151517181e2122222209260000000000000000000000000000161618192122222323230a250000000000000000000000161617191e20222323232323230d23000000000000000000000015151717191d1f2224242424240d2400000000000000000000000016161618181a2023232424240c250000000000000000000000001616171717191d21212323230c260000000000000000000000000017171818181e1e212121260b2600000000000000000000000000001718181919191e1e1e250a270000000000000000000000000000161618191919191919230a2800000000000000000000000000171717191a1a1a1a1a20270b2800000000000000000000000000001718181a1b1b1b1b1b250a2900000000000000000000000000161819191b1b1b1b1c22270b2900000000000000000000001417191a1a1c1c1c1c1d2528280d2800000000000000000000001515181a1a1b1c1c1d1d2226260d290000000000000000000000001616181a1b1b1b1d1d1d23230c2a000000000000000000000016161616191b1c1c1e1e1e1e280d2a000000000000000000000000000017171a1c1d1d1e1e1f250a2b000000000000000000000000000000181b1d1d1d1d1f2028092b0000000000000000000000000000191c1e1e1e1e202527290a2a000000000000000000000000000019191c1d1e1e1e2024260a2b0000000000000000000000000000001a1a1d1d1d1f1f2127092b0000000000000000000000000000191b1e1e1e1e202428280a2a0000000000000000000000141a1a1d1e1e1f1f25252828280d28000000000000000000000011151a1b1b1d1d1f20202525250d290000000000000000000000001216191b1b1b1b1e202020200c2a00000000000000000000000d13171a1c1c1c1c1f212121270d2a0000000000000000000000000014181b1c1c1d1d202121220b2b0000000000000000000000000014191b1b1d1d1e202022270b2b00000000000000000000000f1515191c1c1e1e1e212226280d2a00000000000000000000000e1010161a1a1c1d1f1f2121230d2b0000000000000000000c0c0f0f11151a1a1b1e1e1f1f22260f2b00000000000000000d0d0d10101616191b1c1e1e1e212427102a00000000000d0e0e0e0e11111616161c1c1c1f1f22252727132800000000000c0e0e0f0f0f0f111111171b1d1d1d2020222213290000000a0a0d0d0f0f0f0f0f0f0f12151b1d1d1e1e20202315290107070b0b0e0e1010101010101016161c1c1e1e1e1e2424182808080c0c0f0f1010101111111117171a1c1f1f1f1f24242418260d0d0f0f0f1111121212121717171d1f1f1f1f1f2323232318230a0a0d0d0d101012121212121212181c1e1e1e1e1e1e1e1e18240000000a0a0e0e1111131313131313191c1c1f1f1f1f1f1f152500000000000b0f0f1212131313141419191d1f1f1f1f1f2013250000000000060c0c1010121212141414141a1d1d1e1e1e20132600000000000000000d10101013131515151a1a1c1c1c1f2010260000000000000000000d111114141515151919191d1f1f210f2500000000000000000000000e12121414141414141a1d1d200d2600000000000000000000000f0f121212151515151a1a1c1f0d260000000000000000000a0a0f0f0f13131515151519191d200f250000000000000000000a0a1010131313141414141a1e20200f2300000000000000000000000b0b10101012121212151b1e1e0d2400000000000000000000000b0b0b0b0f0f0f0f1313191b1c0d240000000000000000000a0a0a0a0a0a0a0a1010141419191d0f2300000000000000000b0b0b0b0b0b0b0b11111414141a1d1d102100000000000c0c0c0c0c0c0c0c0c11111115151a1a1c1c1c131e00000000000c0c0c0c0c0c0c0c0c0c0c0c12121515191919131f00000000000d0d0d0d0d0d0d0d0d0d0d0d0d121212141416131f0000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d1111111117151e0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c12121717181c0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d12121216161618190d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d11111111141418170000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f151900000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a131b0000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b121d000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0e1f000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0b21000000000000000000000000000000080808080808080808092300000000000000000000000000000000050505050505050508250000000000000000000000000000000000000000000000000527)
  | 5,3 => (39,125,120,0x3f460249000000000000000000003e3e41034a0000000000000000003c3c3c41044b00000000000000383a3b3d4046064b0000000000002e3438393c3e41074c00000000292d2f3337393d4044094c0026272b2e2e34343b3e3f44490c4b2121212a2c2c2f2f353d3d3f440d4c001c1c262b2b2d2d303b3b3e430c4d1a1a2329292c2e2e363a3a3f460d4d00000024282a2d2e3138383d410a4e000000002a2b2d2f33393c3f42094e0000002b2b2e2e363a3c3d46490a4d000000282c2c2c31373a3b41440a4e000000002d2d2d32363b3f4245094e0000002d2e2e31383a3e4047490a4d2c2d2e2f333739394244474a4a0d4b00282d2f303234343e424245450c4c00232b2e2e3032323b404043430c4d23282b2c303030363c3e4141440d4d000000002c2e3131373c3e3f3f094e0000000000003232373a3a4046074e0000000000003235353e414647074d000000000000003333393f4142064e0000000000003334343e404247074e000000000000003a3e40424547064d0000000000003a3e4042464648074b000000000000003b3b3f414143064c00000000000036363a40404246074c000000000000353b3f3f414545074b00000000363b3c40404046464609493436373c4040414141464646460d46003435373c3e404141414141410c4700333535373b3d4042424242420c48003434343636383e41414242420c490000003535373b3f3f414141440a49000000000036363c3c3f3f3f44084a0000000000003737373c3c3c43074b00000000003737373737374144084b00000000000000353838383e43064c00000000000000363638394142064c0000000000333336393e404247084b0000000000002e3337393d3f46074c0000000000002e2e3437383a42074d00000000002d2d2f3436393d44084d000000000000002e2f3335373e064e000000000000002d2e32323640064e00000000002b2d2d2d2d374047084d0000000000002b2b2b2b343a41074e0000000000282828282f353943084e000000232323232d30363c42470a4d002424242a2e2e383c3d4548480c4b00252525252b2b353a3b4246460c4c002525252626263036383b41430c4d2426262626272d3031383c3c420d4d000000002727282d2e3339393f094e00000000000028293134343a3c074e0000000000002e313137373b45074d000000000000002e2e3232323c064e00000000000029292f2f2f393f074e000000000000002a2a343a3d45064d0000000000003134353d424446074b0000000000000031323a3c3e43064c0000000000002c2d35383a3e40074c000000000000323335393b3d43074b00000000303234363a3c40444409492b2d313133393b3b41414444440d46002a2c2c2e3438383c3c4141410c4700292b2b2d31333339393a3c3c0c48272a2a2a2c303034343539393b0d480000002a2a2b2b3031313434360a490000000029292b2c2c3131313109490000002727272a2c2c2c2c383e0a48000000282828282b2d2d2d33390a49000000002829292c2d2d2e3334094900000029292a2a2c2e2e2f393e0a4826282a2a2a2d2d2f3438393d3f0d46002627292a2b2b2d2f3334383a0c4720222228292b2b2b2e2f3333350d47001b1d1d232727292a2c2c2e2e0c49000000001c1e222626282b2b2c094b0000000000001b1d2121242727074d0000000000000019191c1c1f22064f000000000000000000171a1a1a0451000000000000000000001818180353000000000000000000000015180255)
  | 5,4 => (163,164,24,0x54019f)
  | 6,1 => (2,94,208,0x1a011a000000000000000000000000000000000000000000001a1b021b0000000000000000000000000000000000000000001b1b1b031c000000000000000000000000000000000000001a1b1b1c1c051c0000000000000000000000000000000000001a1a1a1a1c1d061d00000000000000000000000000000000001b1b1b1b1b1b1d071e000000000000000000000000000000191b1c1c1c1c1c1c1e091e0000000000000000000000000000191a1a1c1c1c1c1d1d1d0a1f00000000000000000000000015181a1b1b1d1d1d1d1e1e1e0c1f000000000000000000161616191b1c1c1d1d1e1e1e1e1e1e0f1e000000000000000000161717171a1c1c1c1c1e1f1f1f1f1f0f1f00000000000000000017171818181b1d1d1d1d1f202020200f200000000000000000000018181919191c1d1d1e1e202020200e210000000000000000001819191a1a1a1c1c1e1f1f212121210f2100000000000000000000191a1a1a1a1a1a1d1f20202121220e2200000000000000000000181a1b1b1b1b1b1b1e20202020220e2300000000000000000019191b1c1c1c1c1c1c1f21212121230f230000000000000000000000001c1c1c1c1d1d1d20212122220c24000000000000000000000000001d1d1d1e1e1e20202223230b240000000000000000000000001d1e1e1e1e1e1e21232323230c230000000000000000000000001c1e1f1f1f1f1f1f222424240c2400000000000000000000000000001f2020202020202324240a250000000000000000000000000000202020202121212323250a2500000000000000000000000000001f2121212121212121240a260000000000000000000000000000202121222222222222250a260000000000000000000000002020202223232323232325250c250000000000000000000000002121212123232323232323230c260000000000000000000000000021222224242424242424240b260000000000000000000000002223232424242424242424240c250000000000000000002123232323232323232323232323230f230000000000000000001f22242424242424242424242424240f240000000000000000002020232424252525252525252525250f250000000000000000000021212323252525252525252525250e260000000000000000002121212124262626262626262626260f260000000000000000000022222222252626262626262626270e270000000000000000000021222223232525252525252525270e280000000000000000001f21212323232326262626262626280f280000000000000000000000002224242424262626262627270c290000000000000000000000000024242424242525252728280b290000000000000000000000002323232323232326282828280c280000000000000000000000002124242424242424272929290c290000000000000000000000000000242424242425252829290a2a00000000000000000000000000002223232325262628282a0a2a00000000000000000000000000001f2121212426262626290a2b00000000000000000000000000001e1e1e2225272727272a0a2b0000000000000000000000001f1f1f1f2326272728282a2a0c2a0000000000000000000000001f1f1f2020242626282828280c2b000000000000000000000000001e202121242427292929290b2b0000000000000000000000001f21212121252829292929290c2a0000000000000000001d20222222222628282828282828280f280000000000000000001a1e212222232326262929292929290f29000000000000000000161b1f2121232323232729292929290f2a000000000000001010171c1f1f222424242427272828282a112a00000000000000111111181c1c2023242424242426262629112b0000000000000000121218181d212323232323232323272a102b00000000000000121212191e212124242424242424282a2a112a00000000000000131313131a1e1e22242424242425252828112b00000000000000001414141a1a1f22222323232525252529102b00000000000000141414141b1f1f21212124262626262929112a0000000015151515151b1b1e1e1e22252626262626282828142800000000151515151515151a1a1a1f2325252525252525251429000000001414141414141414141b2023232626262626262614290000151515151515151515151c20202426262626262626261628161616161616161616161c1c212424252525252525252525182600000000000000161d21212323232323232323232323232311230000000000000017171d1d20202024242424242424242424112400000000000000000017171c1c1c212424242424242424240f25000000000000000000161616161d212123232323232323250f2500000000000000000017171717171d1d20202021212121240f260000000000000000001717171717171c1c1c1e1e1e1e22250f26000000000000001616161616161616161a1a1a1a1f232525112500000000000000141414141414141414141414141b202323112600000000000000000015151515151515151515151c2020240f26000000000000000000161616161616161616161c1c2124240f250000000000000016161616161616161616161d21212323231123000000000000001717171717171717171717171d1d202020112400000000000000000000171717171717171717171c1c1c210e240000000000000000000000161616161616161616161d21210d23000000000000000000001717171717171717171d1d2020200e2100000000000000171717171717171717171c1c1c1e1e1e1e111e00000000000000161616161616161616161616161a1a1a1a111f00000000000000001414141414141414141414141414141b101f000000000000001515151515151515151515151515151b1b111e0000000015151515151515151515151515151515151a1a1a141c000000000014141414141414141414141414141414141414131d000000000000121212121212121212121212121212121212121f000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f11210000000000000000000000101010101010101010101010100d230000000000000000000000000000101010101010101010100a25000000000000000000000000000000000f0f0f0f0f0f0f0f082700000000000000000000000000000000000d0d0d0d0d0d0d07290000000000000000000000000000000000000000000a0a0a032b)
  | 6,2 => (47,133,136,0x4545470348000000000000000000000044444446044900000000000000000040414445454506490000000000003e3f4144454546464609480000393d3d3f4143454646464646460d46002f353a3a3e4040424547474747470e472f2f2f36363f3f3f414346464747470f48002f2f30303c3f40404044444646460e492e2e3031383f4040414141444444490f49002f2f31323c3e40414141414141480e4a002f2f3032383b3d404242424242460e4b2e2e30303237393e4141424242434a0f4b000000003131333b3f3f41414144480b4c000000000000373c3c3f3f3f44454a094c000000000000383c3c3c4345484b4b094b000000000000003838384145454949084c000000000000003232323e45464646084d0000000000000000003a434646474b064d000000000000000000000045454748044e00000000000000000000004646484b044e000000000000000000444446484a4c064d000000000000000000000045474749044e00000000000000000000004646484a044e000000000000000000464647474b4b064d0000000000000045454648484b4b4b084b000000000000004343434648484848084c000000000000004244444447494949084d00000000000000000045454849494a064d00000000000000000000004648484a044e00000000000000000000004646494a044e00000000000000000043434749494b064d00000000000000000000004647474a044e000000000000000000000046464649044e00000000000000000044444447474a064d000000000000004545454548484a4a084b000000000000004445464646464848084c000000000000404246464646464646094c000000000000444547474747474747094b0000000042454647474747474747470b493e41434545464646464646464646460f46003b3f4141444747474747474747470e470039393b3b414545474747474747470e4800373739393d4242454545464646460e4900373737373e3e42424244444444490e49003838383838383e3e3e41414141480e4a003838383838383838383d3d3d3d460e4b37373737373737373737373737434a0f4b000000003838383838383838383f480b4c00000000000039393939393939454a094c000000000000393939393a41484b4b094b000000000000003a3a3a3a3b454949084c000000000000003a3a3a3b3b414646084d0000000000000000003b3b3b42424b064d00000000000000000000003c3c3c48044e00000000000000000000003c3d444b044e0000000000000000003b3d3e484a4c064d00000000000000000000003e444749044e00000000000000000000003e43454a044e0000000000000000003d3d3f474b4b064d000000000000003c3e4348484b4b4b084b000000000000003c3d3d4444484848084c000000000000003b3b3d3e3e444444084d0000000000000000003c3e3e3e3e4a064d00000000000000000000003f3f3f46044e00000000000000000000003f3f404a044e0000000000000000003e3e4046494b064d00000000000000000000003f404547044e00000000000000000000003f3f4149044e0000000000000000003d3d4045474a064d000000000000003c3c3f4346484a4a084b000000000000003a3a3d3d40444646084c000000000000393b3b3b3e3e404046094c0000000000003b3b3c3c3e3e424747094b000000003a3a3c3c3c3c43434747470b493538383b3d3d3d3d434343464646460f4600353535393c3d3d3d3d3d424242420e470034363636363a3c3c3c3c3c3c3c3c0e483235363637373a3a3d3d3d3d3d3d440f4800333535373737373b3d3d3d3d3d3e0e4930333336383838383b3b3c3c3c3e440f49002b2b30343637383838383a3a3a3d0e4b000025252c313434373737373737370d4d0000000000002b3131353535383838094f0000000000000000002c3032323636065100000000000000000000002c2c2c3304530000000000000000000000002626260355)
  | 6,3 => (179,180,24,0x6b019f)
  | 7,1 => (49,137,168,0x470148000000000000000000000000000000004646480348000000000000000000000000000000444444470449000000000000000000000000004545454545480649000000000000000000004546464646464648480948000000000000000000444446464646464646460a49000000000000004444454547474747474747470c49000000004143434546464747474747474747470f48414141414446464646464646464646464646461346404242424245474747474747474747474747471347000000004343464747484848484848484848480f48000000000000004646484848484848484848480c49000000000000000047494949494949494949490b490000000000000000004849494949494949494a0a4a0000000000000000004648484848484848484a0a4b0000000000000000000000494949494949494b084b00000000000000000000000000494949494a4a064c000000000000000000000000004848484a4b4b064c0000000000000000000000464646494b4b4b4b084b0000000000000000000000000047474a4c4c4c064c000000000000000000000000000048484b4c4c054d000000000000000000000000004849494b4b4d064d0000000000000000000000000000494949494c054e00000000000000000000000000484a4a4a4a4d064e000000000000000000000046494a4a4b4b4d4d084d0000000000000000000000000000494b4b4b4b054e0000000000000000000000000000004c4c4c4c044e00000000000000000000000000004c4c4c4c4c054d00000000000000000000004b4b4b4b4b4b4b4b084b000000000000000000000000004c4c4c4c4c4c064c00000000000000000000000000004c4c4c4c4c054d000000000000000000000000004a4a4b4b4b4d064d0000000000000000000000000000474949494c054e00000000000000000000000000464646464a4d064e000000000000000000000047474747474b4d4d084d00000000000000000000000000484848484b4b064e0000000000000000000000000048484848484c064e00000000000000000000004949494949494c4c084d000000000000000000494949494949494b4b4b0a4b000000000000000000484848484848484848480a4c000000000000000049494949494949494949490b4c000000000000004949494949494949494949490c4b000000004848484848484848484848484848480f49464646464646464646464646464646464646461346474747474747474747474747474747474747471347000000004848484848484848484848484848480f48000000000000004848484848484848484848480c49000000000000000049494949494949494949490b490000000000000000004949494949494949494a0a4a0000000000000000004848484848484848484a0a4b0000000000000000000000494949494949494b084b00000000000000000000000000494949494a4a064c000000000000000000000000004848484a4b4b064c0000000000000000000000464646494b4b4b4b084b0000000000000000000000000047474a4c4c4c064c000000000000000000000000000048484b4c4c054d000000000000000000000000004849494b4b4d064d0000000000000000000000000000494949494c054e00000000000000000000000000484a4a4a4a4d064e000000000000000000000046494a4a4b4b4d4d084d0000000000000000000000000000494b4b4b4b054e0000000000000000000000000000004c4c4c4c044e00000000000000000000000000004c4c4c4c4c054d00000000000000000000004b4b4b4b4b4b4b4b084b000000000000000000000000004c4c4c4c4c4c064c00000000000000000000000000004c4c4c4c4c054d000000000000000000000000004a4a4b4b4b4d064d0000000000000000000000000000474949494c054e00000000000000000000000000464646464a4d064e000000000000000000000047474747474b4d4d084d00000000000000000000000000474748484b4b064e0000000000000000000000000046484848484c064e00000000000000000000004447494949494c4c084d000000000000000000454849494949494b4b4b0a4b000000000000000000424648484848484848480a4c00000000000000003e434646494949494949490b4c000000000000003f43434749494949494949490c4b000000003f3f3f4447474848484848484848480f494040404044444646464646464646464646464613463f4040404040434343474747474747474747471347000000003f3f3f3f3f3f4447474747474747470f49000000000000004040404040444446464646460c4b000000000000000000404040404040434343440a4d000000000000000000003f3f3f3f3f3f3f3f3f094f000000000000000000000000003d3d3d3d3d3d06510000000000000000000000000000003e3e3e3e0453000000000000000000000000000000003b3e3e03550000000000000000000000000000000000003b0157)
  | 7,2 => (185,186,24,0x82019f)
  | 8,1 => (178,179,24,0x8f019f)
  | _,_ => (0,0,0,0)

def F (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)

def RO (r k : ℕ) : ℕ → Bool := rowOK (stages r (k+1)) (F r k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_0_0 : Holds (everyFrom (RO 1 0) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_0 : verifyStage (stages 1 (0+1)) (F 1 0) = true :=
  verifyStage_of_rows (stages 1 (0+1)) (F 1 0) 2 rfl
    (every_append 2 (every_zero (RO 1 0)) v_1_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_1_0 : Holds (everyFrom (RO 1 1) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_1 : verifyStage (stages 1 (1+1)) (F 1 1) = true :=
  verifyStage_of_rows (stages 1 (1+1)) (F 1 1) 2 rfl
    (every_append 2 (every_zero (RO 1 1)) v_1_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_2_0 : Holds (everyFrom (RO 1 2) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_2 : verifyStage (stages 1 (2+1)) (F 1 2) = true :=
  verifyStage_of_rows (stages 1 (2+1)) (F 1 2) 2 rfl
    (every_append 2 (every_zero (RO 1 2)) v_1_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_3_0 : Holds (everyFrom (RO 1 3) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_3 : verifyStage (stages 1 (3+1)) (F 1 3) = true :=
  verifyStage_of_rows (stages 1 (3+1)) (F 1 3) 2 rfl
    (every_append 2 (every_zero (RO 1 3)) v_1_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_4_0 : Holds (everyFrom (RO 1 4) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_4 : verifyStage (stages 1 (4+1)) (F 1 4) = true :=
  verifyStage_of_rows (stages 1 (4+1)) (F 1 4) 2 rfl
    (every_append 2 (every_zero (RO 1 4)) v_1_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_5_0 : Holds (everyFrom (RO 1 5) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_5 : verifyStage (stages 1 (5+1)) (F 1 5) = true :=
  verifyStage_of_rows (stages 1 (5+1)) (F 1 5) 2 rfl
    (every_append 2 (every_zero (RO 1 5)) v_1_5_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_6_0 : Holds (everyFrom (RO 1 6) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_6 : verifyStage (stages 1 (6+1)) (F 1 6) = true :=
  verifyStage_of_rows (stages 1 (6+1)) (F 1 6) 2 rfl
    (every_append 2 (every_zero (RO 1 6)) v_1_6_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_7_0 : Holds (everyFrom (RO 1 7) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_7 : verifyStage (stages 1 (7+1)) (F 1 7) = true :=
  verifyStage_of_rows (stages 1 (7+1)) (F 1 7) 2 rfl
    (every_append 2 (every_zero (RO 1 7)) v_1_7_0.out rfl)

theorem verified_1 : verifiedLayers stages 1 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_1_0
  · exact v_1_1
  · exact v_1_2
  · exact v_1_3
  · exact v_1_4
  · exact v_1_5
  · exact v_1_6
  · exact v_1_7

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_0_0 : Holds (everyFrom (RO 2 0) 0 9 = true) := ⟨by decide +kernel⟩

theorem v_2_0 : verifyStage (stages 2 (0+1)) (F 2 0) = true :=
  verifyStage_of_rows (stages 2 (0+1)) (F 2 0) 9 rfl
    (every_append 9 (every_zero (RO 2 0)) v_2_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_1_0 : Holds (everyFrom (RO 2 1) 0 17 = true) := ⟨by decide +kernel⟩

theorem v_2_1 : verifyStage (stages 2 (1+1)) (F 2 1) = true :=
  verifyStage_of_rows (stages 2 (1+1)) (F 2 1) 17 rfl
    (every_append 17 (every_zero (RO 2 1)) v_2_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_2_0 : Holds (everyFrom (RO 2 2) 0 33 = true) := ⟨by decide +kernel⟩

theorem v_2_2 : verifyStage (stages 2 (2+1)) (F 2 2) = true :=
  verifyStage_of_rows (stages 2 (2+1)) (F 2 2) 33 rfl
    (every_append 33 (every_zero (RO 2 2)) v_2_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_3_0 : Holds (everyFrom (RO 2 3) 0 62 = true) := ⟨by decide +kernel⟩

theorem v_2_3 : verifyStage (stages 2 (3+1)) (F 2 3) = true :=
  verifyStage_of_rows (stages 2 (3+1)) (F 2 3) 62 rfl
    (every_append 62 (every_zero (RO 2 3)) v_2_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_4_0 : Holds (everyFrom (RO 2 4) 0 86 = true) := ⟨by decide +kernel⟩

theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 86 rfl
    (every_append 86 (every_zero (RO 2 4)) v_2_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_0 : Holds (everyFrom (RO 2 5) 0 120 = true) := ⟨by decide +kernel⟩

theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 120 rfl
    (every_append 120 (every_zero (RO 2 5)) v_2_5_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_6_0 : Holds (everyFrom (RO 2 6) 0 156 = true) := ⟨by decide +kernel⟩

theorem v_2_6 : verifyStage (stages 2 (6+1)) (F 2 6) = true :=
  verifyStage_of_rows (stages 2 (6+1)) (F 2 6) 156 rfl
    (every_append 156 (every_zero (RO 2 6)) v_2_6_0.out rfl)

theorem verified_2 : verifiedLayers stages 2 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_2_0
  · exact v_2_1
  · exact v_2_2
  · exact v_2_3
  · exact v_2_4
  · exact v_2_5
  · exact v_2_6
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_0_0 : Holds (everyFrom (RO 3 0) 0 17 = true) := ⟨by decide +kernel⟩

theorem v_3_0 : verifyStage (stages 3 (0+1)) (F 3 0) = true :=
  verifyStage_of_rows (stages 3 (0+1)) (F 3 0) 17 rfl
    (every_append 17 (every_zero (RO 3 0)) v_3_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_1_0 : Holds (everyFrom (RO 3 1) 0 33 = true) := ⟨by decide +kernel⟩

theorem v_3_1 : verifyStage (stages 3 (1+1)) (F 3 1) = true :=
  verifyStage_of_rows (stages 3 (1+1)) (F 3 1) 33 rfl
    (every_append 33 (every_zero (RO 3 1)) v_3_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_0 : Holds (everyFrom (RO 3 2) 0 65 = true) := ⟨by decide +kernel⟩

theorem v_3_2 : verifyStage (stages 3 (2+1)) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (F 3 2) 65 rfl
    (every_append 65 (every_zero (RO 3 2)) v_3_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_0 : Holds (everyFrom (RO 3 3) 0 101 = true) := ⟨by decide +kernel⟩

theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 101 rfl
    (every_append 101 (every_zero (RO 3 3)) v_3_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_0 : Holds (everyFrom (RO 3 4) 0 150 = true) := ⟨by decide +kernel⟩

theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 150 rfl
    (every_append 150 (every_zero (RO 3 4)) v_3_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_5_0 : Holds (everyFrom (RO 3 5) 0 206 = true) := ⟨by decide +kernel⟩

theorem v_3_5 : verifyStage (stages 3 (5+1)) (F 3 5) = true :=
  verifyStage_of_rows (stages 3 (5+1)) (F 3 5) 206 rfl
    (every_append 206 (every_zero (RO 3 5)) v_3_5_0.out rfl)

theorem verified_3 : verifiedLayers stages 3 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_3_0
  · exact v_3_1
  · exact v_3_2
  · exact v_3_3
  · exact v_3_4
  · exact v_3_5
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_0_0 : Holds (everyFrom (RO 4 0) 0 33 = true) := ⟨by decide +kernel⟩

theorem v_4_0 : verifyStage (stages 4 (0+1)) (F 4 0) = true :=
  verifyStage_of_rows (stages 4 (0+1)) (F 4 0) 33 rfl
    (every_append 33 (every_zero (RO 4 0)) v_4_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_0 : Holds (everyFrom (RO 4 1) 0 64 = true) := ⟨by decide +kernel⟩

theorem v_4_1 : verifyStage (stages 4 (1+1)) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (F 4 1) 64 rfl
    (every_append 64 (every_zero (RO 4 1)) v_4_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_0 : Holds (everyFrom (RO 4 2) 0 92 = true) := ⟨by decide +kernel⟩

theorem v_4_2 : verifyStage (stages 4 (2+1)) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (F 4 2) 92 rfl
    (every_append 92 (every_zero (RO 4 2)) v_4_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_0 : Holds (everyFrom (RO 4 3) 0 131 = true) := ⟨by decide +kernel⟩

theorem v_4_3 : verifyStage (stages 4 (3+1)) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (F 4 3) 131 rfl
    (every_append 131 (every_zero (RO 4 3)) v_4_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_4_0 : Holds (everyFrom (RO 4 4) 0 176 = true) := ⟨by decide +kernel⟩

theorem v_4_4 : verifyStage (stages 4 (4+1)) (F 4 4) = true :=
  verifyStage_of_rows (stages 4 (4+1)) (F 4 4) 176 rfl
    (every_append 176 (every_zero (RO 4 4)) v_4_4_0.out rfl)

theorem verified_4 : verifiedLayers stages 4 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_4_0
  · exact v_4_1
  · exact v_4_2
  · exact v_4_3
  · exact v_4_4
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 62 = true) := ⟨by decide +kernel⟩

theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 62 rfl
    (every_append 62 (every_zero (RO 5 0)) v_5_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 88 = true) := ⟨by decide +kernel⟩

theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 88 rfl
    (every_append 88 (every_zero (RO 5 1)) v_5_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 125 = true) := ⟨by decide +kernel⟩

theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 125 rfl
    (every_append 125 (every_zero (RO 5 2)) v_5_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_3_0 : Holds (everyFrom (RO 5 3) 0 164 = true) := ⟨by decide +kernel⟩

theorem v_5_3 : verifyStage (stages 5 (3+1)) (F 5 3) = true :=
  verifyStage_of_rows (stages 5 (3+1)) (F 5 3) 164 rfl
    (every_append 164 (every_zero (RO 5 3)) v_5_3_0.out rfl)

theorem verified_5 : verifiedLayers stages 5 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_5_0
  · exact v_5_1
  · exact v_5_2
  · exact v_5_3
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_0 : Holds (everyFrom (RO 6 0) 0 94 = true) := ⟨by decide +kernel⟩

theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 94 rfl
    (every_append 94 (every_zero (RO 6 0)) v_6_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_0 : Holds (everyFrom (RO 6 1) 0 133 = true) := ⟨by decide +kernel⟩

theorem v_6_1 : verifyStage (stages 6 (1+1)) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (F 6 1) 133 rfl
    (every_append 133 (every_zero (RO 6 1)) v_6_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_2_0 : Holds (everyFrom (RO 6 2) 0 180 = true) := ⟨by decide +kernel⟩

theorem v_6_2 : verifyStage (stages 6 (2+1)) (F 6 2) = true :=
  verifyStage_of_rows (stages 6 (2+1)) (F 6 2) 180 rfl
    (every_append 180 (every_zero (RO 6 2)) v_6_2_0.out rfl)

theorem verified_6 : verifiedLayers stages 6 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_6_0
  · exact v_6_1
  · exact v_6_2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_0 : Holds (everyFrom (RO 7 0) 0 137 = true) := ⟨by decide +kernel⟩

theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 137 rfl
    (every_append 137 (every_zero (RO 7 0)) v_7_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_1_0 : Holds (everyFrom (RO 7 1) 0 186 = true) := ⟨by decide +kernel⟩

theorem v_7_1 : verifyStage (stages 7 (1+1)) (F 7 1) = true :=
  verifyStage_of_rows (stages 7 (1+1)) (F 7 1) 186 rfl
    (every_append 186 (every_zero (RO 7 1)) v_7_1_0.out rfl)

theorem verified_7 : verifiedLayers stages 7 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_7_0
  · exact v_7_1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_8_0_0 : Holds (everyFrom (RO 8 0) 0 179 = true) := ⟨by decide +kernel⟩

theorem v_8_0 : verifyStage (stages 8 (0+1)) (F 8 0) = true :=
  verifyStage_of_rows (stages 8 (0+1)) (F 8 0) 179 rfl
    (every_append 179 (every_zero (RO 8 0)) v_8_0_0.out rfl)

theorem verified_8 : verifiedLayers stages 8 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_8_0
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem verified (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : verifiedLayers stages r = true := by
  interval_cases r
  · exact verified_1
  · exact verified_2
  · exact verified_3
  · exact verified_4
  · exact verified_5
  · exact verified_6
  · exact verified_7
  · exact verified_8

end St159

namespace N159

def cut : ℕ → ℕ
  | 1 => 1 | 2 => 155 | 3 => 205 | 4 => 175 | 5 => 163 | 6 => 179 | 7 => 185 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 1 | 2 => 15 | 3 => 33 | 4 => 61 | 5 => 84 | 6 => 107 | 7 => 130 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St159.stages r (9-r) (cut r) 159 := by
  interval_cases r <;> decide +kernel

theorem sb_ok (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 8) :
    cb r ≤ cb r ∨ (r = 8 ∧ cb r ≤ 143) ∨ (r = 7 ∧ cb r ≤ 128) := Or.inl (le_refl _)

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 1)

theorem comp1 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 1 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 159 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 1) (Nat.pow 2 15)

theorem comp2 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 15 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 159 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 1) (Nat.pow 2 15) (Nat.pow 2 33)

theorem comp3 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 15 from rfl, show cb 3 = 33 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 159 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 1) (Nat.pow 2 15) (Nat.pow 2 33) (Nat.pow 2 61)

theorem comp4 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 15 from rfl, show cb 3 = 33 from rfl, show cb 4 = 61 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 159 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 1) (Nat.pow 2 15) (Nat.pow 2 33) (Nat.pow 2 61) (Nat.pow 2 84)

theorem comp5 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 15 from rfl, show cb 3 = 33 from rfl, show cb 4 = 61 from rfl, show cb 5 = 84 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 159 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c2 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c3 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c4 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c5 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c6 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c7 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

theorem r_147_130 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 130 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 130)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_130_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 116 with g | g
    · exact R5 c r_147_130_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      · exact R5 c r_147_130_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 123 with g | g
        · exact R5 c r_147_130_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 125 with g | g
          · exact R5 c r_147_130_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 127 with g | g
            · exact R5 c r_147_130_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 129 with g | g
              · exact R5 c r_147_130_c6.out (by omega) (by omega) hf hst
              ·
                exact R5 c r_147_130_c7.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c2 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c3 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c7 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

theorem r_147_131 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 131 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 131)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_131_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 117 with g | g
    · exact R5 c r_147_131_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 121 with g | g
      · exact R5 c r_147_131_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        · exact R5 c r_147_131_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 126 with g | g
          · exact R5 c r_147_131_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 128 with g | g
            · exact R5 c r_147_131_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 130 with g | g
              · exact R5 c r_147_131_c6.out (by omega) (by omega) hf hst
              ·
                exact R5 c r_147_131_c7.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c2 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c3 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c7 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c8 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

theorem r_147_132 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 132 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 132)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_132_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 117 with g | g
    · exact R5 c r_147_132_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 121 with g | g
      · exact R5 c r_147_132_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        · exact R5 c r_147_132_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 126 with g | g
          · exact R5 c r_147_132_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 128 with g | g
            · exact R5 c r_147_132_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 130 with g | g
              · exact R5 c r_147_132_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 131 with g | g
                · exact R5 c r_147_132_c7.out (by omega) (by omega) hf hst
                ·
                  exact R5 c r_147_132_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c2 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c3 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c7 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c8 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c9 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem r_147_133 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 133 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_133_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 117 with g | g
    · exact R5 c r_147_133_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      · exact R5 c r_147_133_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        · exact R5 c r_147_133_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 126 with g | g
          · exact R5 c r_147_133_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 128 with g | g
            · exact R5 c r_147_133_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 130 with g | g
              · exact R5 c r_147_133_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 131 with g | g
                · exact R5 c r_147_133_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 132 with g | g
                  · exact R5 c r_147_133_c8.out (by omega) (by omega) hf hst
                  ·
                    exact R5 c r_147_133_c9.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 112) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c1 : Holds (levelK K5 (Nat.pow 2 112) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c2 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c3 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c4 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c5 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c7 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c8 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c9 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c10 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c11 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c12 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem r_147_134 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 134 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 112 with g | g
  · exact R5 c r_147_134_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 116 with g | g
    · exact R5 c r_147_134_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 119 with g | g
      · exact R5 c r_147_134_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 121 with g | g
        · exact R5 c r_147_134_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 124 with g | g
          · exact R5 c r_147_134_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 126 with g | g
            · exact R5 c r_147_134_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 128 with g | g
              · exact R5 c r_147_134_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 129 with g | g
                · exact R5 c r_147_134_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 130 with g | g
                  · exact R5 c r_147_134_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 131 with g | g
                    · exact R5 c r_147_134_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 132 with g | g
                      · exact R5 c r_147_134_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 133 with g | g
                        · exact R5 c r_147_134_c11.out (by omega) (by omega) hf hst
                        ·
                          exact R5 c r_147_134_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 111) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c1 : Holds (levelK K5 (Nat.pow 2 111) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c2 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c3 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c4 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c5 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c6 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c7 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c8 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c9 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c10 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c11 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c12 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c13 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c14 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c15 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c16 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c17 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem r_147_135 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 135 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 111 with g | g
  · exact R5 c r_147_135_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 113 with g | g
    · exact R5 c r_147_135_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 116 with g | g
      · exact R5 c r_147_135_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 118 with g | g
        · exact R5 c r_147_135_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 120 with g | g
          · exact R5 c r_147_135_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 122 with g | g
            · exact R5 c r_147_135_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 124 with g | g
              · exact R5 c r_147_135_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 125 with g | g
                · exact R5 c r_147_135_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 126 with g | g
                  · exact R5 c r_147_135_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 127 with g | g
                    · exact R5 c r_147_135_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 128 with g | g
                      · exact R5 c r_147_135_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 129 with g | g
                        · exact R5 c r_147_135_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 130 with g | g
                          · exact R5 c r_147_135_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 131 with g | g
                            · exact R5 c r_147_135_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 132 with g | g
                              · exact R5 c r_147_135_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 133 with g | g
                                · exact R5 c r_147_135_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 134 with g | g
                                  · exact R5 c r_147_135_c16.out (by omega) (by omega) hf hst
                                  ·
                                    exact R5 c r_147_135_c17.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c2 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c3 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c4 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c5 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c7 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c11 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c12 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c13 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem r_147_136 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 136 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_136_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 116 with g | g
    · exact R5 c r_147_136_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 119 with g | g
      · exact R5 c r_147_136_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 122 with g | g
        · exact R5 c r_147_136_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 125 with g | g
          · exact R5 c r_147_136_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 126 with g | g
            · exact R5 c r_147_136_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 128 with g | g
              · exact R5 c r_147_136_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 130 with g | g
                · exact R5 c r_147_136_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 131 with g | g
                  · exact R5 c r_147_136_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 132 with g | g
                    · exact R5 c r_147_136_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 133 with g | g
                      · exact R5 c r_147_136_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 134 with g | g
                        · exact R5 c r_147_136_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 135 with g | g
                          · exact R5 c r_147_136_c12.out (by omega) (by omega) hf hst
                          ·
                            exact R5 c r_147_136_c13.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 114) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c1 : Holds (levelK K5 (Nat.pow 2 114) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c2 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c3 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c5 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c7 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c8 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c9 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c10 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c11 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c12 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem r_147_137 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 114 with g | g
  · exact R5 c r_147_137_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 118 with g | g
    · exact R5 c r_147_137_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 121 with g | g
      · exact R5 c r_147_137_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        · exact R5 c r_147_137_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 127 with g | g
          · exact R5 c r_147_137_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 128 with g | g
            · exact R5 c r_147_137_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 130 with g | g
              · exact R5 c r_147_137_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 132 with g | g
                · exact R5 c r_147_137_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 133 with g | g
                  · exact R5 c r_147_137_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 134 with g | g
                    · exact R5 c r_147_137_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 135 with g | g
                      · exact R5 c r_147_137_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 136 with g | g
                        · exact R5 c r_147_137_c11.out (by omega) (by omega) hf hst
                        ·
                          exact R5 c r_147_137_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 114) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c1 : Holds (levelK K5 (Nat.pow 2 114) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c2 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c3 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c4 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c5 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c7 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c11 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c12 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c13 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c14 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c15 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem r_147_138 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 114 with g | g
  · exact R5 c r_147_138_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 117 with g | g
    · exact R5 c r_147_138_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      · exact R5 c r_147_138_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 123 with g | g
        · exact R5 c r_147_138_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 125 with g | g
          · exact R5 c r_147_138_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 128 with g | g
            · exact R5 c r_147_138_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 129 with g | g
              · exact R5 c r_147_138_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 130 with g | g
                · exact R5 c r_147_138_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 131 with g | g
                  · exact R5 c r_147_138_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 132 with g | g
                    · exact R5 c r_147_138_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 133 with g | g
                      · exact R5 c r_147_138_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 134 with g | g
                        · exact R5 c r_147_138_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 135 with g | g
                          · exact R5 c r_147_138_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 136 with g | g
                            · exact R5 c r_147_138_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 137 with g | g
                              · exact R5 c r_147_138_c14.out (by omega) (by omega) hf hst
                              ·
                                exact R5 c r_147_138_c15.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 114) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c1 : Holds (levelK K5 (Nat.pow 2 114) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c2 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c3 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c6 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c7 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c8 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c9 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c10 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c11 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c12 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c13 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c14 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem r_147_139 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 114 with g | g
  · exact R5 c r_147_139_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 118 with g | g
    · exact R5 c r_147_139_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 121 with g | g
      · exact R5 c r_147_139_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        · exact R5 c r_147_139_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 126 with g | g
          · exact R5 c r_147_139_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 129 with g | g
            · exact R5 c r_147_139_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 131 with g | g
              · exact R5 c r_147_139_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 132 with g | g
                · exact R5 c r_147_139_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 133 with g | g
                  · exact R5 c r_147_139_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 134 with g | g
                    · exact R5 c r_147_139_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 135 with g | g
                      · exact R5 c r_147_139_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 136 with g | g
                        · exact R5 c r_147_139_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 137 with g | g
                          · exact R5 c r_147_139_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 138 with g | g
                            · exact R5 c r_147_139_c13.out (by omega) (by omega) hf hst
                            ·
                              exact R5 c r_147_139_c14.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c2 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c3 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c4 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c5 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c7 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c11 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c12 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c13 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c14 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c15 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c16 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c17 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem r_147_140 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_140_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 117 with g | g
    · exact R5 c r_147_140_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      · exact R5 c r_147_140_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 122 with g | g
        · exact R5 c r_147_140_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 124 with g | g
          · exact R5 c r_147_140_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 126 with g | g
            · exact R5 c r_147_140_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 129 with g | g
              · exact R5 c r_147_140_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 130 with g | g
                · exact R5 c r_147_140_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 131 with g | g
                  · exact R5 c r_147_140_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 132 with g | g
                    · exact R5 c r_147_140_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 133 with g | g
                      · exact R5 c r_147_140_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 134 with g | g
                        · exact R5 c r_147_140_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 135 with g | g
                          · exact R5 c r_147_140_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 136 with g | g
                            · exact R5 c r_147_140_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 137 with g | g
                              · exact R5 c r_147_140_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 138 with g | g
                                · exact R5 c r_147_140_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 139 with g | g
                                  · exact R5 c r_147_140_c16.out (by omega) (by omega) hf hst
                                  ·
                                    exact R5 c r_147_140_c17.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c1 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c2 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c3 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c4 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c5 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c6 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c7 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c11 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c12 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c13 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem r_147_141 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 115 with g | g
  · exact R5 c r_147_141_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 120 with g | g
    · exact R5 c r_147_141_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      · exact R5 c r_147_141_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        · exact R5 c r_147_141_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 128 with g | g
          · exact R5 c r_147_141_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 131 with g | g
            · exact R5 c r_147_141_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 133 with g | g
              · exact R5 c r_147_141_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 135 with g | g
                · exact R5 c r_147_141_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 136 with g | g
                  · exact R5 c r_147_141_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 137 with g | g
                    · exact R5 c r_147_141_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 138 with g | g
                      · exact R5 c r_147_141_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 139 with g | g
                        · exact R5 c r_147_141_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 140 with g | g
                          · exact R5 c r_147_141_c12.out (by omega) (by omega) hf hst
                          ·
                            exact R5 c r_147_141_c13.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c2 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c3 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c4 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c5 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c7 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c8 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c9 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c10 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c11 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c12 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c13 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c14 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c15 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c16 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c17 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c18 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem r_147_142 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_142_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 117 with g | g
    · exact R5 c r_147_142_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      · exact R5 c r_147_142_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 123 with g | g
        · exact R5 c r_147_142_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 125 with g | g
          · exact R5 c r_147_142_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 126 with g | g
            · exact R5 c r_147_142_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 128 with g | g
              · exact R5 c r_147_142_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 131 with g | g
                · exact R5 c r_147_142_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 132 with g | g
                  · exact R5 c r_147_142_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 133 with g | g
                    · exact R5 c r_147_142_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 134 with g | g
                      · exact R5 c r_147_142_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 135 with g | g
                        · exact R5 c r_147_142_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 136 with g | g
                          · exact R5 c r_147_142_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 137 with g | g
                            · exact R5 c r_147_142_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 138 with g | g
                              · exact R5 c r_147_142_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 139 with g | g
                                · exact R5 c r_147_142_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 140 with g | g
                                  · exact R5 c r_147_142_c16.out (by omega) (by omega) hf hst
                                  ·
                                    rcases Nat.lt_or_ge a 141 with g | g
                                    · exact R5 c r_147_142_c17.out (by omega) (by omega) hf hst
                                    ·
                                      exact R5 c r_147_142_c18.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c2 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c3 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c4 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c6 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c7 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c9 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c10 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c11 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c12 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c13 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c14 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c15 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c16 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c17 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c18 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c19 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem r_147_143 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_143_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 117 with g | g
    · exact R5 c r_147_143_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      · exact R5 c r_147_143_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 123 with g | g
        · exact R5 c r_147_143_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 126 with g | g
          · exact R5 c r_147_143_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 127 with g | g
            · exact R5 c r_147_143_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 128 with g | g
              · exact R5 c r_147_143_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 130 with g | g
                · exact R5 c r_147_143_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 132 with g | g
                  · exact R5 c r_147_143_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 133 with g | g
                    · exact R5 c r_147_143_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 134 with g | g
                      · exact R5 c r_147_143_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 135 with g | g
                        · exact R5 c r_147_143_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 136 with g | g
                          · exact R5 c r_147_143_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 137 with g | g
                            · exact R5 c r_147_143_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 138 with g | g
                              · exact R5 c r_147_143_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 139 with g | g
                                · exact R5 c r_147_143_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 140 with g | g
                                  · exact R5 c r_147_143_c16.out (by omega) (by omega) hf hst
                                  ·
                                    rcases Nat.lt_or_ge a 141 with g | g
                                    · exact R5 c r_147_143_c17.out (by omega) (by omega) hf hst
                                    ·
                                      rcases Nat.lt_or_ge a 142 with g | g
                                      · exact R5 c r_147_143_c18.out (by omega) (by omega) hf hst
                                      ·
                                        exact R5 c r_147_143_c19.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c2 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c3 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c4 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c7 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c10 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c11 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c12 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c13 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c14 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c15 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c16 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c17 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c18 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c19 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c20 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem r_147_144 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_144_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 117 with g | g
    · exact R5 c r_147_144_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      · exact R5 c r_147_144_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 123 with g | g
        · exact R5 c r_147_144_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 126 with g | g
          · exact R5 c r_147_144_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 128 with g | g
            · exact R5 c r_147_144_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 129 with g | g
              · exact R5 c r_147_144_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 130 with g | g
                · exact R5 c r_147_144_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 131 with g | g
                  · exact R5 c r_147_144_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 133 with g | g
                    · exact R5 c r_147_144_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 134 with g | g
                      · exact R5 c r_147_144_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 135 with g | g
                        · exact R5 c r_147_144_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 136 with g | g
                          · exact R5 c r_147_144_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 137 with g | g
                            · exact R5 c r_147_144_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 138 with g | g
                              · exact R5 c r_147_144_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 139 with g | g
                                · exact R5 c r_147_144_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 140 with g | g
                                  · exact R5 c r_147_144_c16.out (by omega) (by omega) hf hst
                                  ·
                                    rcases Nat.lt_or_ge a 141 with g | g
                                    · exact R5 c r_147_144_c17.out (by omega) (by omega) hf hst
                                    ·
                                      rcases Nat.lt_or_ge a 142 with g | g
                                      · exact R5 c r_147_144_c18.out (by omega) (by omega) hf hst
                                      ·
                                        rcases Nat.lt_or_ge a 143 with g | g
                                        · exact R5 c r_147_144_c19.out (by omega) (by omega) hf hst
                                        ·
                                          exact R5 c r_147_144_c20.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c2 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c3 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c7 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c8 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c9 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c10 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c11 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c12 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c13 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c14 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c15 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c16 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c17 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c18 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c19 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c20 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem r_147_145 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_145_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 118 with g | g
    · exact R5 c r_147_145_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 121 with g | g
      · exact R5 c r_147_145_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        · exact R5 c r_147_145_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 126 with g | g
          · exact R5 c r_147_145_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 128 with g | g
            · exact R5 c r_147_145_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 130 with g | g
              · exact R5 c r_147_145_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 131 with g | g
                · exact R5 c r_147_145_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 132 with g | g
                  · exact R5 c r_147_145_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 134 with g | g
                    · exact R5 c r_147_145_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 135 with g | g
                      · exact R5 c r_147_145_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 136 with g | g
                        · exact R5 c r_147_145_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 137 with g | g
                          · exact R5 c r_147_145_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 138 with g | g
                            · exact R5 c r_147_145_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 139 with g | g
                              · exact R5 c r_147_145_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 140 with g | g
                                · exact R5 c r_147_145_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 141 with g | g
                                  · exact R5 c r_147_145_c16.out (by omega) (by omega) hf hst
                                  ·
                                    rcases Nat.lt_or_ge a 142 with g | g
                                    · exact R5 c r_147_145_c17.out (by omega) (by omega) hf hst
                                    ·
                                      rcases Nat.lt_or_ge a 143 with g | g
                                      · exact R5 c r_147_145_c18.out (by omega) (by omega) hf hst
                                      ·
                                        rcases Nat.lt_or_ge a 144 with g | g
                                        · exact R5 c r_147_145_c19.out (by omega) (by omega) hf hst
                                        ·
                                          exact R5 c r_147_145_c20.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c2 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c3 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c4 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c5 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c7 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c11 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c12 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c13 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c14 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c15 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c16 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c17 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c18 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c19 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c20 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c21 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c22 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem r_147_146 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_146_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 117 with g | g
    · exact R5 c r_147_146_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      · exact R5 c r_147_146_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 122 with g | g
        · exact R5 c r_147_146_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 124 with g | g
          · exact R5 c r_147_146_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 126 with g | g
            · exact R5 c r_147_146_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 128 with g | g
              · exact R5 c r_147_146_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 130 with g | g
                · exact R5 c r_147_146_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 131 with g | g
                  · exact R5 c r_147_146_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 132 with g | g
                    · exact R5 c r_147_146_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 133 with g | g
                      · exact R5 c r_147_146_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 134 with g | g
                        · exact R5 c r_147_146_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 136 with g | g
                          · exact R5 c r_147_146_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 137 with g | g
                            · exact R5 c r_147_146_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 138 with g | g
                              · exact R5 c r_147_146_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 139 with g | g
                                · exact R5 c r_147_146_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 140 with g | g
                                  · exact R5 c r_147_146_c16.out (by omega) (by omega) hf hst
                                  ·
                                    rcases Nat.lt_or_ge a 141 with g | g
                                    · exact R5 c r_147_146_c17.out (by omega) (by omega) hf hst
                                    ·
                                      rcases Nat.lt_or_ge a 142 with g | g
                                      · exact R5 c r_147_146_c18.out (by omega) (by omega) hf hst
                                      ·
                                        rcases Nat.lt_or_ge a 143 with g | g
                                        · exact R5 c r_147_146_c19.out (by omega) (by omega) hf hst
                                        ·
                                          rcases Nat.lt_or_ge a 144 with g | g
                                          · exact R5 c r_147_146_c20.out (by omega) (by omega) hf hst
                                          ·
                                            rcases Nat.lt_or_ge a 145 with g | g
                                            · exact R5 c r_147_146_c21.out (by omega) (by omega) hf hst
                                            ·
                                              exact R5 c r_147_146_c22.out (by omega) (by omega) hf hst

theorem slice_147 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 147)
    (h7 : ∃ x ∈ C, 128 ≤ x) :
    ∃ S ⊆ insert 159 (insert 147 C), ∃ T ⊆ insert 159 (insert 147 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨a,c,haC,_,h7a,hf,hst⟩ := slice_core (by decide) cut_le St159.verified cert 128 143 sb_ok
    147 C (by decide) hC hsub (by decide) h7 hno
  have hlt : a < 147 := (Finset.mem_Ico.mp (hsub haC)).2
  have h7a : 130 ≤ a := h7a
  rcases Nat.lt_or_ge a 131 with g | g
  · obtain rfl : a = 130 := by omega
    exact r_147_130 c hst
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    · obtain rfl : a = 131 := by omega
      exact r_147_131 c hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      · obtain rfl : a = 132 := by omega
        exact r_147_132 c hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        · obtain rfl : a = 133 := by omega
          exact r_147_133 c hst
        ·
          rcases Nat.lt_or_ge a 135 with g | g
          · obtain rfl : a = 134 := by omega
            exact r_147_134 c hst
          ·
            rcases Nat.lt_or_ge a 136 with g | g
            · obtain rfl : a = 135 := by omega
              exact r_147_135 c hst
            ·
              rcases Nat.lt_or_ge a 137 with g | g
              · obtain rfl : a = 136 := by omega
                exact r_147_136 c hst
              ·
                rcases Nat.lt_or_ge a 138 with g | g
                · obtain rfl : a = 137 := by omega
                  exact r_147_137 c hst
                ·
                  rcases Nat.lt_or_ge a 139 with g | g
                  · obtain rfl : a = 138 := by omega
                    exact r_147_138 c hst
                  ·
                    rcases Nat.lt_or_ge a 140 with g | g
                    · obtain rfl : a = 139 := by omega
                      exact r_147_139 c hst
                    ·
                      rcases Nat.lt_or_ge a 141 with g | g
                      · obtain rfl : a = 140 := by omega
                        exact r_147_140 c hst
                      ·
                        rcases Nat.lt_or_ge a 142 with g | g
                        · obtain rfl : a = 141 := by omega
                          exact r_147_141 c hst
                        ·
                          rcases Nat.lt_or_ge a 143 with g | g
                          · obtain rfl : a = 142 := by omega
                            exact r_147_142 c hst
                          ·
                            rcases Nat.lt_or_ge a 144 with g | g
                            · obtain rfl : a = 143 := by omega
                              exact r_147_143 c hst
                            ·
                              rcases Nat.lt_or_ge a 145 with g | g
                              · obtain rfl : a = 144 := by omega
                                exact r_147_144 c hst
                              ·
                                rcases Nat.lt_or_ge a 146 with g | g
                                · obtain rfl : a = 145 := by omega
                                  exact r_147_145 c hst
                                ·
                                  obtain rfl : a = 146 := by omega
                                  exact r_147_146 c hst

end N159

end OMA.SumDistinct9H2

theorem sub_H2 : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro a b C h1 h2 hb1 hb2 hba hC hsub hx _ _
  obtain rfl : a = 159 := by omega
  obtain rfl : b = 147 := by omega
  exact OMA.SumDistinct9H2.N159.slice_147 C hC hsub hx

end

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H3_R1_H1_R1.H2 :=
  OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H3_R1_H1_R1_H2_R1.main sub_H1 sub_H2

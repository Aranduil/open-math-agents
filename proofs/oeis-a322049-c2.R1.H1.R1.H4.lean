import OMAReductions.R_oeis_a322049_c2_R1_H1_R1
import Mathlib

-- Strip collision certificate for oeis-a322049-c2.R1.H1.R1.H4.
-- Credit: @Zihanbubu
-- Adapted from PR #414198 (oeis-a322049-c2.R1.H2, Apache-2.0):
-- BentCore, the two strip bridges, locality, bitboard and signature lemmas.
-- Here the moving strip has depth 24 and blocks of length 32.
-- The new two-seed age certificate proves coverage of every single hit
-- at an interior site by an earlier hit at one of three prescribed ages.
-- This is proved at every positive multiple of 32.
-- The earlier credits in PR #414198 follow.

--
-- Sources and credit (Apache-2.0 / mathematical architecture):
-- * @Valdemar1703, OMA PR #406273 (oeis-a322049-c2.R1) and the bent-sector mathematical argument &
--   certificate design in research/oeis-a322049/Bent/ (commit 6a887914e269d4a647550ca0fe3d2e867f2f4762).
-- * @GuillaumeBAUD-coder, OMA PR #399975 (Statement: oeis-a322049-c2), based on OEIS A322049 / A322050 / A319018
--   (Sudharsan Rajendiran) and @PythonProgrammer77 notes 3322955 and 3323369.
-- * Prior knight-automaton results and sector geometry: @rantech-za (PR #194167), @egil10 (PR #334536),
--   @a458312 (PRs #342819, #343100), @Cameron-Lyons (A319018 note 2921709), @vavo (notes 3202340, 3202564),
--   @ksepehr (PR #287958), and @ddanila (A322048 passable-edge audit).

namespace BentCore

open OMA.S_oeis_a322049_c2
open OMA.R_oeis_a322049_c2_R1.Corner

abbrev Cell := ℤ × ℤ

def knightList : List Cell :=
  [(2, 1), (1, 2), (-1, 2), (-2, 1), (-2, -1), (-1, -2), (1, -2), (2, -1)]

lemma knightList_nodup : knightList.Nodup := by decide

lemma mem_knightList (d : Cell) : d ∈ knightList ↔ d ∈ knight := by
  rw [knight_mem]
  simp only [knightList, List.mem_cons, List.not_mem_nil, or_false]
  tauto

lemma knightList_neg {d : Cell} (hd : d ∈ knightList) : -d ∈ knightList := by
  simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def hitCount (B : Cell → Bool) (p : Cell) : ℕ :=
  (knightList.filter (fun d => B (p + d))).length

def stepB (B H : Cell → Bool) (p : Cell) : Bool :=
  !H p && decide (hitCount B p = 1)

def stepH (B H : Cell → Bool) (p : Cell) : Bool :=
  H p || knightList.any (fun d => B (p + d))

def evolve (B0 H0 : Cell → Bool) : ℕ → (Cell → Bool) × (Cell → Bool)
  | 0 => (B0, H0)
  | t + 1 =>
    let st := evolve B0 H0 t
    (stepB st.1 st.2, stepH st.1 st.2)

def originB (p : Cell) : Bool := decide (p = (0, 0))

def baseBH (t : ℕ) : (Cell → Bool) × (Cell → Bool) :=
  evolve originB originB t

lemma evolve_H_step (B0 H0 : Cell → Bool) (t : ℕ) (p : Cell)
    (h : (evolve B0 H0 t).2 p = true) : (evolve B0 H0 (t + 1)).2 p = true := by
  simp [evolve, stepH, h]

lemma evolve_H_mono (B0 H0 : Cell → Bool) {t u : ℕ} (htu : t ≤ u) (p : Cell)
    (h : (evolve B0 H0 t).2 p = true) : (evolve B0 H0 u).2 p = true := by
  induction u, htu using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact evolve_H_step B0 H0 k p ih

lemma evolve_B_false_of_H (B0 H0 : Cell → Bool) {t u : ℕ} (htu : t < u) (p : Cell)
    (h : (evolve B0 H0 t).2 p = true) : (evolve B0 H0 u).1 p = false := by
  obtain ⟨k, rfl⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩
  have hk : (evolve B0 H0 k).2 p = true := evolve_H_mono B0 H0 (by omega) p h
  simp [evolve, stepB, hk]

lemma evolve_add (B0 H0 : Cell → Bool) (m n : ℕ) :
    evolve B0 H0 (m + n) = evolve (evolve B0 H0 m).1 (evolve B0 H0 m).2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [evolve, ih]

lemma hitCount_eq_card (B : Cell → Bool) (p : Cell) :
    hitCount B p = ((nbrs p).filter (fun q => B q = true)).card := by
  unfold hitCount
  have h1 : (knightList.filter (fun d => B (p + d))).length =
      ((knightList.filter (fun d => B (p + d))).toFinset).card := by
    rw [List.toFinset_card_of_nodup (knightList_nodup.filter _)]
  rw [h1]
  apply Finset.card_bij (fun d _ => p + d)
  · intro d hd
    simp only [List.mem_toFinset, List.mem_filter] at hd
    refine Finset.mem_filter.mpr ⟨?_, hd.2⟩
    rw [mem_nbrs]
    have hsub : p + d - p = d := by abel
    rw [hsub]
    exact (mem_knightList d).mp hd.1
  · intro d1 _ d2 _ h
    exact add_left_cancel h
  · intro q hq
    obtain ⟨hqn, hqb⟩ := Finset.mem_filter.mp hq
    rw [mem_nbrs] at hqn
    refine ⟨q - p, ?_, by abel⟩
    simp only [List.mem_toFinset, List.mem_filter]
    refine ⟨(mem_knightList _).mpr hqn, ?_⟩
    have hadd : p + (q - p) = q := by abel
    rwa [hadd]

lemma baseBH_spec (t : ℕ) :
    (∀ p, (baseBH t).1 p = true ↔ (if t = 0 then p ∈ gen 0 else p ∈ gen t \ gen (t - 1))) ∧
    (∀ p, (baseBH t).2 p = true ↔ p ∈ gen t ∨ (0 < t ∧ ∃ d ∈ knight, p + d ∈ gen (t - 1))) := by
  induction t with
  | zero =>
    constructor
    · intro p; simp [baseBH, evolve, originB, gen]
    · intro p; simp [baseBH, evolve, originB, gen]
  | succ t ih =>
    obtain ⟨ihB, ihH⟩ := ih
    have hB : ∀ p, (baseBH (t + 1)).1 p = true ↔ p ∈ gen (t + 1) \ gen t := by
      intro p
      simp only [baseBH, evolve, stepB, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq]
      change (baseBH t).2 p = false ∧ hitCount (baseBH t).1 p = 1 ↔ p ∈ gen (t + 1) \ gen t
      rw [hitCount_eq_card]
      constructor
      · rintro ⟨hH, hcard⟩
        have hnotH : ¬ (p ∈ gen t ∨ (0 < t ∧ ∃ d ∈ knight, p + d ∈ gen (t - 1))) := by
          intro h; have := (ihH p).mpr h; rw [this] at hH; exact Bool.noConfusion hH
        have hp_not : p ∉ gen t := fun h => hnotH (Or.inl h)
        have hfil : ((nbrs p).filter (fun q => (baseBH t).1 q = true)) =
            ((nbrs p).filter (fun q => q ∈ gen t)) := by
          ext q
          simp only [Finset.mem_filter, ihB]
          constructor
          · rintro ⟨hqn, hqB⟩
            refine ⟨hqn, ?_⟩
            split_ifs at hqB with ht0
            · subst ht0; exact hqB
            · exact (Finset.mem_sdiff.mp hqB).1
          · rintro ⟨hqn, hqg⟩
            refine ⟨hqn, ?_⟩
            split_ifs with ht0
            · subst ht0; exact hqg
            · refine Finset.mem_sdiff.mpr ⟨hqg, ?_⟩
              intro hqold
              apply hnotH
              right
              refine ⟨by omega, q - p, (mem_nbrs p q).mp hqn, ?_⟩
              have hadd : p + (q - p) = q := by abel
              rwa [hadd]
        rw [hfil] at hcard
        exact Finset.mem_sdiff.mpr ⟨(birth_iff t p).mpr (Or.inr hcard), hp_not⟩
      · intro hnew
        obtain ⟨hp1, hp0⟩ := Finset.mem_sdiff.mp hnew
        have hcard : ((nbrs p).filter (fun q => q ∈ gen t)).card = 1 :=
          ((birth_iff t p).mp hp1).resolve_left hp0
        have hno_old : ∀ q ∈ nbrs p, 0 < t → q ∉ gen (t - 1) := by
          intro q hqn htpos hqold
          obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
          simp only [Nat.add_sub_cancel] at hqold
          have hq_new := parent_new hnew (gen_mono u hqold) (reverse_step hqn)
          exact (Finset.mem_sdiff.mp hq_new).2 hqold
        have hHfalse : (baseBH t).2 p = false := by
          cases hval : (baseBH t).2 p with
          | false => rfl
          | true =>
            exfalso
            rcases (ihH p).mp hval with h | ⟨htpos, d, hd, hpd⟩
            · exact hp0 h
            · have hmem : p + d ∈ nbrs p := by
                rw [mem_nbrs]
                have hsub : p + d - p = d := by abel
                rw [hsub]; exact hd
              exact hno_old (p + d) hmem htpos hpd
        refine ⟨hHfalse, ?_⟩
        have hfil : ((nbrs p).filter (fun q => (baseBH t).1 q = true)) =
            ((nbrs p).filter (fun q => q ∈ gen t)) := by
          ext q
          simp only [Finset.mem_filter, ihB]
          constructor
          · rintro ⟨hqn, hqB⟩
            refine ⟨hqn, ?_⟩
            split_ifs at hqB with ht0
            · subst ht0; exact hqB
            · exact (Finset.mem_sdiff.mp hqB).1
          · rintro ⟨hqn, hqg⟩
            refine ⟨hqn, ?_⟩
            split_ifs with ht0
            · subst ht0; exact hqg
            · exact Finset.mem_sdiff.mpr ⟨hqg, hno_old q hqn (by omega)⟩
        rw [hfil]
        exact hcard
    refine ⟨by intro p; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact hB p, ?_⟩
    intro p
    simp only [baseBH, evolve, stepH, Bool.or_eq_true, List.any_eq_true]
    change (baseBH t).2 p = true ∨ (∃ d ∈ knightList, (baseBH t).1 (p + d) = true) ↔
      p ∈ gen (t + 1) ∨ (0 < t + 1 ∧ ∃ d ∈ knight, p + d ∈ gen t)
    rw [ihH p]
    constructor
    · rintro ((h | ⟨htpos, d, hd, hpd⟩) | ⟨d, hd, hpd⟩)
      · exact Or.inl (gen_mono t h)
      · right
        refine ⟨Nat.succ_pos t, d, hd, ?_⟩
        obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at hpd
        exact gen_mono u hpd
      · right
        refine ⟨Nat.succ_pos t, d, (mem_knightList d).mp hd, ?_⟩
        have hpd' := (ihB (p + d)).mp hpd
        split_ifs at hpd' with ht0
        · subst ht0; exact hpd'
        · exact (Finset.mem_sdiff.mp hpd').1
    · rintro (hp1 | ⟨_, d, hd, hpd⟩)
      · rcases (mem_gen_succ t p).mp hp1 with hp0 | ⟨⟨a, ha, hna⟩, _, _⟩
        · exact Or.inl (Or.inl hp0)
        · have hpa : a ∈ nbrs p := reverse_step hna
          have hd' : a - p ∈ knight := (mem_nbrs p a).mp hpa
          have ha_eq : p + (a - p) = a := by abel
          by_cases ht0 : t = 0
          · subst ht0
            right
            refine ⟨a - p, (mem_knightList _).mpr hd', (ihB _).mpr ?_⟩
            simpa [ha_eq] using ha
          · by_cases haold : a ∈ gen (t - 1)
            · left; right; exact ⟨by omega, a - p, hd', by rwa [ha_eq]⟩
            · right
              refine ⟨a - p, (mem_knightList _).mpr hd', (ihB _).mpr ?_⟩
              simp only [ht0, ↓reduceIte, ha_eq]
              exact Finset.mem_sdiff.mpr ⟨ha, haold⟩
      · by_cases ht0 : t = 0
        · subst ht0
          right
          refine ⟨d, (mem_knightList d).mpr hd, (ihB _).mpr ?_⟩
          simpa using hpd
        · by_cases hpdold : p + d ∈ gen (t - 1)
          · left; right; exact ⟨by omega, d, hd, hpdold⟩
          · right
            refine ⟨d, (mem_knightList d).mpr hd, (ihB _).mpr ?_⟩
            simp only [ht0, ↓reduceIte]
            exact Finset.mem_sdiff.mpr ⟨hpd, hpdold⟩

lemma baseB_iff_new {t : ℕ} (ht : 0 < t) (p : Cell) :
    (baseBH t).1 p = true ↔ p ∈ gen t \ gen (t - 1) := by
  have h := (baseBH_spec t).1 p
  simpa [Nat.ne_of_gt ht] using h

lemma baseH_iff_touched (t : ℕ) (p : Cell) :
    (baseBH t).2 p = true ↔ p ∈ gen t ∨ (0 < t ∧ ∃ d ∈ knight, p + d ∈ gen (t - 1)) :=
  (baseBH_spec t).2 p

def inD (t : ℕ) (p : Cell) : Prop :=
  |p.1| ≤ 2 * (t : ℤ) ∧ |p.2| ≤ 2 * (t : ℤ) ∧ |p.1| + |p.2| ≤ 3 * (t : ℤ)

lemma knight_delta {d : Cell} (hd : d ∈ knightList) :
    |d.1| ≤ 2 ∧ |d.2| ≤ 2 ∧ |d.1| + |d.2| = 3 := by
  simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma inD_step {t : ℕ} {p d : Cell} (hp : inD t p) (hd : d ∈ knightList) :
    inD (t + 1) (p + d) := by
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨d1, d2, d3⟩ := knight_delta hd
  have hx : |(p + d).1| ≤ |p.1| + |d.1| := abs_add_le p.1 d.1
  have hy : |(p + d).2| ≤ |p.2| + |d.2| := abs_add_le p.2 d.2
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> omega

lemma evolve_B_inD {B0 H0 : Cell → Bool}
    (hB0 : ∀ p, B0 p = true → inD 0 p) (t : ℕ) (p : Cell)
    (hp : (evolve B0 H0 t).1 p = true) : inD t p := by
  induction t generalizing p with
  | zero => exact hB0 p hp
  | succ t ih =>
    simp only [evolve, stepB, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hlen : (knightList.filter (fun d => (evolve B0 H0 t).1 (p + d))).length = 1 := hp.2
    have hpos : 0 < (knightList.filter (fun d => (evolve B0 H0 t).1 (p + d))).length := by omega
    obtain ⟨d, hd⟩ := List.exists_mem_of_length_pos hpos
    rw [List.mem_filter] at hd
    have hq := ih (p + d) hd.2
    have hstep := inD_step hq (knightList_neg hd.1)
    have heq : (p + d) + (-d) = p := by abel
    rwa [heq] at hstep

lemma evolve_H_inD {B0 H0 : Cell → Bool}
    (hB0 : ∀ p, B0 p = true → inD 0 p) (hH0 : ∀ p, H0 p = true → inD 0 p)
    (t : ℕ) (p : Cell) (hp : (evolve B0 H0 t).2 p = true) : inD t p := by
  induction t generalizing p with
  | zero => exact hH0 p hp
  | succ t ih =>
    simp only [evolve, stepH, Bool.or_eq_true, List.any_eq_true] at hp
    rcases hp with h | ⟨d, hd, hpd⟩
    · obtain ⟨h1, h2, h3⟩ := ih p h
      refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> omega
    · have hq := evolve_B_inD hB0 t (p + d) hpd
      have hstep := inD_step hq (knightList_neg hd)
      have heq : (p + d) + (-d) = p := by abel
      rwa [heq] at hstep

lemma baseB_inD (t : ℕ) (p : Cell) (hp : (baseBH t).1 p = true) : inD t p :=
  evolve_B_inD (by intro q hq; simp [originB] at hq; subst hq; simp [inD]) t p hp

lemma baseH_inD (t : ℕ) (p : Cell) (hp : (baseBH t).2 p = true) : inD t p :=
  evolve_H_inD
    (by intro q hq; simp [originB] at hq; subst hq; simp [inD])
    (by intro q hq; simp [originB] at hq; subst hq; simp [inD]) t p hp

end BentCore

namespace BentCorner

open BentCore

lemma testBit_pow2_sub_one (n i : ℕ) : (((1 <<< n) - 1 : ℕ)).testBit i = decide (i < n) := by
  have h1 : (1 <<< n : ℕ) = 2 ^ n := by simp [Nat.shiftLeft_eq]
  rw [h1]
  exact Nat.testBit_two_pow_sub_one n i

lemma foldl_bit_count {α : Type} (g : α → ℕ) (idx : ℕ) (ms : List α) (o m : ℕ) :
    let res := ms.foldl (fun (acc : ℕ × ℕ) x =>
      let c := g x
      (acc.1 ||| c, acc.2 ||| (acc.1 &&& c))) (o, m)
    let cnt := (ms.filter (fun x => (g x).testBit idx)).length
    res.1.testBit idx = (o.testBit idx || decide (1 ≤ cnt)) ∧
    res.2.testBit idx = (m.testBit idx || (o.testBit idx && decide (1 ≤ cnt)) || decide (2 ≤ cnt)) := by
  induction ms generalizing o m with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.filter_cons]
    have h := ih (o ||| g x) (m ||| (o &&& g x))
    dsimp only at h ⊢
    rw [h.1, h.2, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and]
    cases hbx : (g x).testBit idx <;>
      simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;>
      (generalize (rest.filter (fun y => (g y).testBit idx)).length = cnt
       cases o.testBit idx <;> cases m.testBit idx <;>
         (cases cnt with
          | zero => simp
          | succ n => cases n <;> simp))

lemma testBit_birth_expr (one prev many idx : ℕ) :
    (one ^^^ (one &&& (prev ||| many))).testBit idx =
      (one.testBit idx && !prev.testBit idx && !many.testBit idx) := by
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  cases one.testBit idx <;> cases prev.testBit idx <;> cases many.testBit idx <;> rfl

lemma testBit_one_eq_decide (i : ℕ) : (1 : ℕ).testBit i = decide (i = 0) := by
  cases i with
  | zero => decide
  | succ i => simp [Nat.testBit_succ]

end BentCorner

namespace BentStrip

open BentCore BentCorner

/-! ### Part 1: Pure Bool-valued Strip Automaton (`c = 2` axial, `c = 3` diagonal, `d ≤ 24`) -/

def stripAllowed (wall : Bool) (h : ℤ) : Bool :=
  !wall || decide (h = -1 ∨ 1 ≤ h)

def stripMoves (c : ℕ) : List (ℤ × ℕ) :=
  if c = 2 then
    [(1, 0), (-1, 0), (2, 1), (-2, 1), (2, 3), (-2, 3), (1, 4), (-1, 4)]
  else
    [(1, 0), (-1, 0), (3, 2), (-3, 2), (3, 4), (-3, 4), (1, 6), (-1, 6)]

def stripHitCount (c : ℕ) (B : ℤ × ℕ → Bool) (h : ℤ) (d : ℕ) : ℕ :=
  ((stripMoves c).filter (fun m => decide (m.2 ≤ d) && B (h - m.1, d - m.2))).length

def stripStepB (c : ℕ) (wall : Bool) (B H : ℤ × ℕ → Bool) (p : ℤ × ℕ) : Bool :=
  decide (p.2 ≤ 24) && stripAllowed wall p.1 &&
    !(decide (c ≤ p.2) && H (p.1, p.2 - c)) &&
    decide (stripHitCount c B p.1 p.2 = 1)

def stripStepH (c : ℕ) (wall : Bool) (B H : ℤ × ℕ → Bool) (p : ℤ × ℕ) : Bool :=
  decide (p.2 ≤ 24) && stripAllowed wall p.1 &&
    ((decide (c ≤ p.2) && H (p.1, p.2 - c)) ||
     (stripMoves c).any (fun m => decide (m.2 ≤ p.2) && B (p.1 - m.1, p.2 - m.2)))

def stripEvolve (c : ℕ) (wall : Bool) (B0 H0 : ℤ × ℕ → Bool) :
    ℕ → (ℤ × ℕ → Bool) × (ℤ × ℕ → Bool)
  | 0 => (B0, H0)
  | s + 1 =>
    let st := stripEvolve c wall B0 H0 s
    (stripStepB c wall st.1 st.2, stripStepH c wall st.1 st.2)

lemma stripEvolve_add (c : ℕ) (wall : Bool) (B0 H0 : ℤ × ℕ → Bool) (m n : ℕ) :
    stripEvolve c wall B0 H0 (m + n) =
      stripEvolve c wall (stripEvolve c wall B0 H0 m).1 (stripEvolve c wall B0 H0 m).2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [stripEvolve, ih]

lemma stripMoves_bounds {c : ℕ} (hc : c = 2 ∨ c = 3) {m : ℤ × ℕ} (hm : m ∈ stripMoves c) :
    |m.1| ≤ 1 + (m.2 : ℤ) ∧ |m.1| ≤ (c : ℤ) ∧ m.2 ≤ 6 := by
  rcases hc with rfl | rfl
  · simp only [stripMoves, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [stripMoves, show ¬(3 = 2) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma strip_B_reach {c : ℕ} (hc : c = 2 ∨ c = 3) (wall : Bool) (B0 H0 : ℤ × ℕ → Bool)
    (S : ℤ → Prop) (hS : ∀ (h : ℤ) (d : ℕ), B0 (h, d) = true → d = 0 ∧ S h) (s : ℕ) :
    ∀ h d, (stripEvolve c wall B0 H0 s).1 (h, d) = true →
      ∃ u, S u ∧ |h - u| ≤ (s : ℤ) + (d : ℤ) ∧ |h - u| ≤ (c : ℤ) * (s : ℤ) := by
  induction s with
  | zero =>
    intro h d hb
    obtain ⟨rfl, hu⟩ := hS h d hb
    exact ⟨h, hu, by simp, by simp⟩
  | succ s ih =>
    intro h d hb
    simp only [stripEvolve, stripStepB, Bool.and_eq_true, decide_eq_true_eq] at hb
    have hpos : 0 < ((stripMoves c).filter
        (fun m => decide (m.2 ≤ d) && (stripEvolve c wall B0 H0 s).1 (h - m.1, d - m.2))).length := by
      unfold stripHitCount at hb; omega
    obtain ⟨m, hm⟩ := List.exists_mem_of_length_pos hpos
    rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨u, hu, h1, h2⟩ := ih (h - m.1) (d - m.2) hm.2.2
    obtain ⟨mb1, mb2, _⟩ := stripMoves_bounds hc hm.1
    have htri : |h - u| ≤ |(h - m.1) - u| + |m.1| := by
      have : h - u = ((h - m.1) - u) + m.1 := by ring
      rw [this]; exact abs_add_le _ _
    have hdcast : ((d - m.2 : ℕ) : ℤ) = (d : ℤ) - (m.2 : ℤ) := Nat.cast_sub hm.2.1
    rw [hdcast] at h1
    refine ⟨u, hu, ?_, ?_⟩ <;> push_cast <;> linarith

/-- Erasing preexisting marks outside radius 24 of `S` preserves all births `B_s` and all marks
    at `d < c * s` (in particular ALL of `B_32` and `H_32` on `d ≤ 24`!). -/
lemma strip_erase_marks {c : ℕ} (hc : c = 2 ∨ c = 3) (wall : Bool)
    (B0 H0 H0' : ℤ × ℕ → Bool) (S : ℤ → Prop)
    (hS : ∀ (h : ℤ) (d : ℕ), B0 (h, d) = true → d = 0 ∧ S h)
    (hH : ∀ h d, d ≤ 24 → (∃ u, S u ∧ |h - u| ≤ 24) → H0 (h, d) = H0' (h, d)) :
    ∀ s : ℕ,
      (∀ p, (stripEvolve c wall B0 H0 s).1 p = (stripEvolve c wall B0 H0' s).1 p) ∧
      (∀ h d, d ≤ 24 →
        (d < c * s ∨ ∃ u, S u ∧ |h - u| ≤ 24 - ((d : ℤ) - (c : ℤ) * (s : ℤ))) →
        (stripEvolve c wall B0 H0 s).2 (h, d) = (stripEvolve c wall B0 H0' s).2 (h, d)) := by
  intro s
  induction s with
  | zero =>
    constructor
    · intro p; rfl
    · intro h d hd hcond
      rcases hcond with hlt | ⟨u, hu, hdist⟩
      · omega
      · exact hH h d hd ⟨u, hu, by simp at hdist; omega⟩
  | succ s ih =>
    obtain ⟨ihB, ihH⟩ := ih
    have ihB_fun : (stripEvolve c wall B0 H0 s).1 = (stripEvolve c wall B0 H0' s).1 := funext ihB
    have hB : ∀ p, (stripEvolve c wall B0 H0 (s + 1)).1 p = (stripEvolve c wall B0 H0' (s + 1)).1 p := by
      intro ⟨h, d⟩
      simp only [stripEvolve, stripStepB, ihB_fun]
      by_cases hd14 : d ≤ 24
      · by_cases hhit : stripHitCount c (stripEvolve c wall B0 H0' s).1 h d = 1
        · by_cases hcd : c ≤ d
          · have hpos : 0 < ((stripMoves c).filter
                (fun m => decide (m.2 ≤ d) && (stripEvolve c wall B0 H0' s).1 (h - m.1, d - m.2))).length := by
              unfold stripHitCount at hhit; omega
            obtain ⟨m, hm⟩ := List.exists_mem_of_length_pos hpos
            rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hm
            obtain ⟨u, hu, _, h2⟩ := strip_B_reach hc wall B0 H0' S hS s (h - m.1) (d - m.2) hm.2.2
            obtain ⟨_, mb2, _⟩ := stripMoves_bounds hc hm.1
            have htri : |h - u| ≤ |(h - m.1) - u| + |m.1| := by
              have : h - u = ((h - m.1) - u) + m.1 := by ring
              rw [this]; exact abs_add_le _ _
            have hdist : |h - u| ≤ (c : ℤ) * ((s + 1 : ℕ) : ℤ) := by push_cast; linarith
            have heqH : (stripEvolve c wall B0 H0 s).2 (h, d - c) =
                (stripEvolve c wall B0 H0' s).2 (h, d - c) := by
              apply ihH h (d - c) (by omega)
              by_cases hlt : d - c < c * s
              · exact Or.inl hlt
              · right
                refine ⟨u, hu, ?_⟩
                have hdcast : ((d - c : ℕ) : ℤ) = (d : ℤ) - (c : ℤ) := Nat.cast_sub hcd
                rw [hdcast]
                push_cast at hdist
                omega
            rw [heqH]
          · simp [hcd]
        · simp [hhit]
      · simp [hd14]
    refine ⟨hB, ?_⟩
    intro h d hd hcond
    simp only [stripEvolve, stripStepH, ihB_fun]
    by_cases hcd : c ≤ d
    · have heqH : (stripEvolve c wall B0 H0 s).2 (h, d - c) =
          (stripEvolve c wall B0 H0' s).2 (h, d - c) := by
        apply ihH h (d - c) (by omega)
        rcases hcond with hlt | ⟨u, hu, hdist⟩
        · left
          have : c * (s + 1) = c * s + c := by ring
          omega
        · right
          refine ⟨u, hu, ?_⟩
          have hdcast : ((d - c : ℕ) : ℤ) = (d : ℤ) - (c : ℤ) := Nat.cast_sub hcd
          rw [hdcast]
          push_cast at hdist ⊢
          linarith
      rw [heqH]
    · simp [hcd]

lemma strip_erase_marks_32 {c : ℕ} (hc : c = 2 ∨ c = 3) (wall : Bool)
    (B0 H0 H0' : ℤ × ℕ → Bool) (S : ℤ → Prop)
    (hS : ∀ (h : ℤ) (d : ℕ), B0 (h, d) = true → d = 0 ∧ S h)
    (hH : ∀ h d, d ≤ 24 → (∃ u, S u ∧ |h - u| ≤ 24) → H0 (h, d) = H0' (h, d)) :
    (∀ p, (stripEvolve c wall B0 H0 32).1 p = (stripEvolve c wall B0 H0' 32).1 p) ∧
    (∀ h d, d ≤ 24 → (stripEvolve c wall B0 H0 32).2 (h, d) = (stripEvolve c wall B0 H0' 32).2 (h, d)) := by
  have h := strip_erase_marks hc wall B0 H0 H0' S hS hH 32
  refine ⟨h.1, fun h' d hd => h.2 h' d hd (Or.inl (by rcases hc with rfl | rfl <;> omega))⟩

lemma strip_translate (c : ℕ) (B0 H0 : ℤ × ℕ → Bool) (δ : ℤ) (s : ℕ) (h : ℤ) (d : ℕ) :
    (stripEvolve c false (fun p => B0 (p.1 + δ, p.2)) (fun p => H0 (p.1 + δ, p.2)) s).1 (h, d) =
      (stripEvolve c false B0 H0 s).1 (h + δ, d) ∧
    (stripEvolve c false (fun p => B0 (p.1 + δ, p.2)) (fun p => H0 (p.1 + δ, p.2)) s).2 (h, d) =
      (stripEvolve c false B0 H0 s).2 (h + δ, d) := by
  induction s generalizing h d with
  | zero => exact ⟨rfl, rfl⟩
  | succ s ih =>
    have ihB : (stripEvolve c false (fun p => B0 (p.1 + δ, p.2)) (fun p => H0 (p.1 + δ, p.2)) s).1 =
        (fun p => (stripEvolve c false B0 H0 s).1 (p.1 + δ, p.2)) := funext (fun ⟨h', d'⟩ => (ih h' d').1)
    have ihH : (stripEvolve c false (fun p => B0 (p.1 + δ, p.2)) (fun p => H0 (p.1 + δ, p.2)) s).2 =
        (fun p => (stripEvolve c false B0 H0 s).2 (p.1 + δ, p.2)) := funext (fun ⟨h', d'⟩ => (ih h' d').2)
    have hcnt : stripHitCount c (fun p => (stripEvolve c false B0 H0 s).1 (p.1 + δ, p.2)) h d =
        stripHitCount c (stripEvolve c false B0 H0 s).1 (h + δ) d := by
      unfold stripHitCount; congr 1; apply List.filter_congr
      intro m _
      have heq : h - m.1 + δ = h + δ - m.1 := by ring
      dsimp only; rw [heq]
    constructor
    · simp only [stripEvolve, stripStepB, ihB, ihH, hcnt, stripAllowed]; rfl
    · simp only [stripEvolve, stripStepH, ihB, ihH, stripAllowed]
      congr 1; congr 1
      apply congrArg (List.any (stripMoves c))
      funext m
      have heq : h - m.1 + δ = h + δ - m.1 := by ring
      rw [heq]

end BentStrip


namespace BentStripBits

open BentCore BentCorner BentStrip

/-! ### Bitboard evaluator for `stripEvolve` on `h ∈ [-hOff .. hMax - hOff]`, `d ∈ [0..24]` -/

def stripRowMask (wall : Bool) (hOff hMax : ℕ) : ℕ :=
  if wall then
    (((1 <<< (hMax + 1)) - 1) ^^^ ((1 <<< (hOff + 1)) - 1)) ||| (1 <<< (hOff - 1))
  else
    (1 <<< (hMax + 1)) - 1

def stripBitMask (wall : Bool) (hOff hMax : ℕ) : ℕ :=
  let pitch := hMax + 8
  let rmask := stripRowMask wall hOff hMax
  (List.range 25).foldl (fun acc d => acc ||| (rmask <<< (d * pitch))) 0

def stripBitShifts (c pitch : ℕ) : List (Bool × ℕ) :=
  if c = 2 then
    [(true, 1), (false, 1),
     (true, pitch + 2), (true, pitch - 2),
     (true, 3 * pitch + 2), (true, 3 * pitch - 2),
     (true, 4 * pitch + 1), (true, 4 * pitch - 1)]
  else
    [(true, 1), (false, 1),
     (true, 2 * pitch + 3), (true, 2 * pitch - 3),
     (true, 4 * pitch + 3), (true, 4 * pitch - 3),
     (true, 6 * pitch + 1), (true, 6 * pitch - 1)]

def stripShiftMask (b mask : ℕ) (isL : Bool) (k : ℕ) : ℕ :=
  (if isL then b <<< k else b >>> k) &&& mask

def stepStripBits (c : ℕ) (wall : Bool) (hOff hMax : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let pitch := hMax + 8
  let mask := stripBitMask wall hOff hMax
  let (b, h) := st
  let (one, many) := (stripBitShifts c pitch).foldl (fun (acc : ℕ × ℕ) s =>
    let v := stripShiftMask b mask s.1 s.2
    (acc.1 ||| v, acc.2 ||| (acc.1 &&& v))) (0, 0)
  let prev := (h <<< (c * pitch)) &&& mask
  (one ^^^ (one &&& (prev ||| many)), prev ||| one)

def iterStripBits (c : ℕ) (wall : Bool) (hOff hMax : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, st => st
  | n + 1, st => iterStripBits c wall hOff hMax n (stepStripBits c wall hOff hMax st)

lemma iterStripBits_add (c : ℕ) (wall : Bool) (hOff hMax m n : ℕ) (st : ℕ × ℕ) :
    iterStripBits c wall hOff hMax (m + n) st =
      iterStripBits c wall hOff hMax n (iterStripBits c wall hOff hMax m st) := by
  induction m generalizing st with
  | zero => simp [iterStripBits]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (stepStripBits c wall hOff hMax st)

lemma stripRowMask_testBit {wall : Bool} {hOff hMax ix : ℕ} (h1 : 1 ≤ hOff) (h2 : hOff ≤ hMax) :
    (stripRowMask wall hOff hMax).testBit ix =
      (decide (ix ≤ hMax) && stripAllowed wall ((ix : ℤ) - (hOff : ℤ))) := by
  unfold stripRowMask stripAllowed
  cases wall with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or, Bool.and_true]
    rw [testBit_pow2_sub_one]
    by_cases h : ix ≤ hMax <;> simp [h, show (ix < hMax + 1) ↔ (ix ≤ hMax) by omega]
  | true =>
    simp only [↓reduceIte, Bool.not_true, Bool.false_or]
    rw [Nat.testBit_or, Nat.testBit_xor, testBit_pow2_sub_one, testBit_pow2_sub_one,
      Nat.testBit_shiftLeft, testBit_one_eq_decide]
    have hbit : (decide (hOff - 1 ≤ ix) && decide (ix - (hOff - 1) = 0)) = decide (ix = hOff - 1) := by
      by_cases he : ix = hOff - 1
      · subst he; simp
      · by_cases hle : hOff - 1 ≤ ix
        · have : ix - (hOff - 1) ≠ 0 := by omega
          simp [he, hle, this]
        · simp [he, hle]
    rw [hbit]
    by_cases hle : ix ≤ hMax
    · by_cases hgt : hOff < ix
      · have a1 : ix < hMax + 1 := by omega
        have a2 : ¬ ix < hOff + 1 := by omega
        have a3 : 1 ≤ (ix : ℤ) - (hOff : ℤ) := by omega
        simp [hle, a1, a2, a3]
      · by_cases hm1 : ix = hOff - 1
        · have a1 : ix < hMax + 1 := by omega
          have a2 : ix < hOff + 1 := by omega
          have a3 : (ix : ℤ) - (hOff : ℤ) = -1 := by omega
          simp only [decide_eq_true hle, decide_eq_true a1, decide_eq_true a2, decide_eq_true hm1,
            Bool.xor_self, Bool.false_or, Bool.true_and, decide_eq_true (Or.inl a3)]
        · have a1 : ix < hMax + 1 := by omega
          have a2 : ix < hOff + 1 := by omega
          have a3 : ¬ ((ix : ℤ) - (hOff : ℤ) = -1 ∨ 1 ≤ (ix : ℤ) - (hOff : ℤ)) := by omega
          simp [hle, hm1, a1, a2, a3]
    · have a1 : ¬ ix < hMax + 1 := by omega
      have a2 : ¬ ix < hOff + 1 := by omega
      have a3 : ¬ ix = hOff - 1 := by omega
      simp [hle, a1, a2, a3]

lemma stripBitMask_testBit {wall : Bool} {hOff hMax d ix : ℕ}
    (h1 : 1 ≤ hOff) (h2 : hOff ≤ hMax) (hix : ix < hMax + 8) :
    (stripBitMask wall hOff hMax).testBit (d * (hMax + 8) + ix) =
      (decide (d ≤ 24) && decide (ix ≤ hMax) && stripAllowed wall ((ix : ℤ) - (hOff : ℤ))) := by
  unfold stripBitMask
  set pitch := hMax + 8
  set rmask := stripRowMask wall hOff hMax
  have hfold : ∀ (l : List ℕ) (init idx : ℕ),
      (l.foldl (fun acc d' => acc ||| (rmask <<< (d' * pitch))) init).testBit idx =
        (init.testBit idx || l.any (fun d' => decide (d' * pitch ≤ idx) && rmask.testBit (idx - d' * pitch))) := by
    intro l
    induction l with
    | nil => intro init idx; simp
    | cons d' rest ih =>
      intro init idx
      simp only [List.foldl_cons, List.any_cons]
      rw [ih, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_assoc]
  rw [hfold, Nat.zero_testBit, Bool.false_or]
  have hrm : ∀ k, rmask.testBit k = true → k ≤ hMax := by
    intro k hk
    rw [stripRowMask_testBit h1 h2] at hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    exact hk.1
  by_cases hcond : d ≤ 24 ∧ ix ≤ hMax ∧ stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = true
  · simp only [hcond.1, hcond.2.1, hcond.2.2, decide_true, Bool.true_and]
    rw [List.any_eq_true]
    refine ⟨d, List.mem_range.mpr (by omega), ?_⟩
    have hle : d * pitch ≤ d * pitch + ix := Nat.le_add_right _ _
    have hsub : d * pitch + ix - d * pitch = ix := by omega
    rw [decide_eq_true hle, Bool.true_and, hsub, stripRowMask_testBit h1 h2]
    simp [hcond.2.1, hcond.2.2]
  · have hrhs : (decide (d ≤ 24) && decide (ix ≤ hMax) && stripAllowed wall ((ix : ℤ) - (hOff : ℤ))) = false := by
      cases hv : (decide (d ≤ 24) && decide (ix ≤ hMax) && stripAllowed wall ((ix : ℤ) - (hOff : ℤ))) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        exact (hcond ⟨hv.1.1, hv.1.2, hv.2⟩).elim
    rw [hrhs, Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA; rcases hA with ⟨d', hd', hbit⟩
    rw [List.mem_range] at hd'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
    have hle_max := hrm _ hbit.2
    have hd_eq : d' = d := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : (d' + 1) * pitch ≤ d * pitch := Nat.mul_le_mul_right pitch hlt
        have hexp : (d' + 1) * pitch = d' * pitch + pitch := by ring
        omega
      · have hmul : (d + 1) * pitch ≤ d' * pitch := Nat.mul_le_mul_right pitch hgt
        have hexp : (d + 1) * pitch = d * pitch + pitch := by ring
        omega
    subst d'
    have hsub : d * pitch + ix - d * pitch = ix := by omega
    rw [hsub, stripRowMask_testBit h1 h2] at hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
    exact hcond ⟨by omega, hbit.2.1, hbit.2.2⟩

def StripBitMatches (wall : Bool) (hOff hMax : ℕ) (B H : ℤ × ℕ → Bool) (st : ℕ × ℕ) : Prop :=
  (∀ i, (stripBitMask wall hOff hMax).testBit i = false → st.1.testBit i = false ∧ st.2.testBit i = false) ∧
  (∀ ix d : ℕ, ix ≤ hMax → d ≤ 24 →
    st.1.testBit (d * (hMax + 8) + ix) = B ((ix : ℤ) - (hOff : ℤ), d) ∧
    st.2.testBit (d * (hMax + 8) + ix) = H ((ix : ℤ) - (hOff : ℤ), d))

lemma filter_cons_length_eq {α β : Type} (f : α → Bool) (g : β → Bool) {a : α} {b : β}
    {la : List α} {lb : List β} (h1 : f a = g b) (h2 : (la.filter f).length = (lb.filter g).length) :
    ((a :: la).filter f).length = ((b :: lb).filter g).length := by
  simp only [List.filter_cons, h1]; split_ifs <;> simp [h2]

lemma foldl_strip_clean (b mask idx : ℕ) (hmask : mask.testBit idx = false)
    (ms : List (Bool × ℕ)) (o m : ℕ) (ho : o.testBit idx = false) (hm : m.testBit idx = false) :
    let res := ms.foldl (fun (acc : ℕ × ℕ) s =>
      let v := stripShiftMask b mask s.1 s.2
      (acc.1 ||| v, acc.2 ||| (acc.1 &&& v))) (o, m)
    res.1.testBit idx = false ∧ res.2.testBit idx = false := by
  induction ms generalizing o m with
  | nil => exact ⟨ho, hm⟩
  | cons s rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · unfold stripShiftMask; simp [Nat.testBit_or, Nat.testBit_and, ho, hmask]
    · unfold stripShiftMask; simp [Nat.testBit_or, Nat.testBit_and, hm, ho, hmask]

lemma stepStripBits_sound {c : ℕ} (hc : c = 2 ∨ c = 3) (wall : Bool) {hOff hMax : ℕ}
    (h1 : 1 ≤ hOff) (h2 : hOff ≤ hMax) (h3 : 10 ≤ hMax)
    {B H : ℤ × ℕ → Bool} {st : ℕ × ℕ}
    (hm : StripBitMatches wall hOff hMax B H st)
    (hBsupp : ∀ h d, B (h, d) = true → -(hOff : ℤ) + 3 ≤ h ∧ h ≤ (hMax : ℤ) - (hOff : ℤ) - 3) :
    StripBitMatches wall hOff hMax (stripStepB c wall B H) (stripStepH c wall B H)
      (stepStripBits c wall hOff hMax st) := by
  set pitch := hMax + 8
  set mask := stripBitMask wall hOff hMax
  have hclean_out : ∀ i, mask.testBit i = false →
      (stepStripBits c wall hOff hMax st).1.testBit i = false ∧
      (stepStripBits c wall hOff hMax st).2.testBit i = false := by
    intro i hi
    unfold stepStripBits
    dsimp only
    have hfc := foldl_strip_clean st.1 mask i hi (stripBitShifts c pitch) 0 0
      (Nat.zero_testBit i) (Nat.zero_testBit i)
    dsimp only at hfc
    have hp0 : ((st.2 <<< (c * pitch)) &&& mask).testBit i = false := by
      rw [Nat.testBit_and, hi, Bool.and_false]
    constructor
    · rw [testBit_birth_expr, hfc.1]; rfl
    · rw [Nat.testBit_or, hp0, hfc.1]; rfl
  refine ⟨hclean_out, ?_⟩
  intro ix d hix hd
  set idx := d * pitch + ix
  set h : ℤ := (ix : ℤ) - (hOff : ℤ)
  by_cases hall : stripAllowed wall h = false
  · have hmf : mask.testBit idx = false := by
      unfold mask idx pitch
      rw [stripBitMask_testBit h1 h2 (by omega)]
      have hall' : stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = false := hall
      simp [hall']
    have hco := hclean_out idx hmf
    constructor
    · rw [hco.1]; unfold stripStepB; simp [hall]
    · rw [hco.2]; unfold stripStepH; simp [hall]
  · have hallt : stripAllowed wall h = true := by cases hv : stripAllowed wall h <;> simp_all
    have hmt : mask.testBit idx = true := by
      unfold mask idx pitch
      rw [stripBitMask_testBit h1 h2 (by omega)]
      have hallt' : stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = true := hallt
      simp [hd, hix, hallt']
    have hprev : ((st.2 <<< (c * pitch)) &&& mask).testBit idx =
        (decide (c ≤ d) && H (h, d - c)) := by
      rw [Nat.testBit_and, hmt, Bool.and_true, Nat.testBit_shiftLeft]
      by_cases hcd : c ≤ d
      · have hle : c * pitch ≤ idx := by
          unfold idx; have := Nat.mul_le_mul_right pitch hcd; omega
        have hsub : idx - c * pitch = (d - c) * pitch + ix := by
          unfold idx
          have h1' : (d - c) * pitch + c * pitch = d * pitch := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hcd]
          omega
        rw [decide_eq_true hle, Bool.true_and, hsub, decide_eq_true hcd, Bool.true_and]
        exact (hm.2 ix (d - c) hix (by omega)).2
      · have hgt : ¬ c * pitch ≤ idx := by
          unfold idx
          have h1' : (d + 1) * pitch ≤ c * pitch := Nat.mul_le_mul_right pitch (by omega)
          have h2' : (d + 1) * pitch = d * pitch + pitch := by ring
          omega
        simp [hgt, hcd]
    have hmove : ∀ (isL : Bool) (k : ℕ) (dh : ℤ) (dd : ℕ),
        ((isL = true ∧ dd = 0 ∧ dh = 1 ∧ k = 1) ∨
         (isL = false ∧ dd = 0 ∧ dh = -1 ∧ k = 1) ∨
         (isL = true ∧ 1 ≤ dd ∧ dd ≤ 6 ∧ -3 ≤ dh ∧ dh ≤ 3 ∧ (k : ℤ) = (dd : ℤ) * (pitch : ℤ) + dh)) →
        (stripShiftMask st.1 mask isL k).testBit idx =
          (decide (dd ≤ d) && B (h - dh, d - dd)) := by
      intro isL k dh dd hspec
      unfold stripShiftMask
      rw [Nat.testBit_and, hmt, Bool.and_true]
      rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, hdd1, hdd6, hdh1, hdh2, hk⟩
      · simp only [↓reduceIte, Nat.zero_le, decide_true, Bool.true_and, Nat.sub_zero, Nat.testBit_shiftLeft]
        by_cases hix0 : ix = 0
        · have hB0 : B (h - 1, d) = false := by
            cases hv : B (h - 1, d) with | false => rfl | true =>
              exfalso; have := (hBsupp _ _ hv).1; omega
          rw [hB0]
          by_cases hd0 : d = 0
          · subst hd0 hix0; unfold idx; simp
          · have hle : 1 ≤ idx := by
              unfold idx pitch
              calc 1 ≤ 1 * (hMax + 8) := by omega
                _ ≤ d * (hMax + 8) := Nat.mul_le_mul_right _ (by omega)
                _ ≤ d * (hMax + 8) + ix := Nat.le_add_right _ _
            rw [decide_eq_true hle, Bool.true_and]
            have hsub : idx - 1 = (d - 1) * pitch + (hMax + 7) := by
              unfold idx pitch; rw [hix0]
              have h1' : (d - 1) * (hMax + 8) + (hMax + 8) = d * (hMax + 8) := by
                rw [← Nat.succ_mul]; congr 1; omega
              omega
            rw [hsub]
            apply (hm.1 _ _).1
            unfold pitch
            rw [stripBitMask_testBit h1 h2 (by omega)]
            simp [show ¬ hMax + 7 ≤ hMax by omega]
        · have hle : 1 ≤ idx := by unfold idx; omega
          have hsub : idx - 1 = d * pitch + (ix - 1) := by unfold idx; omega
          rw [decide_eq_true hle, Bool.true_and, hsub]
          have hhm : (((ix - 1 : ℕ) : ℤ) - (hOff : ℤ)) = h - 1 := by omega
          rw [(hm.2 (ix - 1) d (by omega) hd).1, hhm]
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_le, decide_true, Bool.true_and, Nat.sub_zero,
          Nat.testBit_shiftRight]
        by_cases hixm : ix = hMax
        · have hB0 : B (h - (-1), d) = false := by
            cases hv : B (h - (-1), d) with | false => rfl | true =>
              exfalso; have := (hBsupp _ _ hv).2; omega
          rw [hB0]
          have hadd : idx + 1 = d * pitch + (hMax + 1) := by unfold idx; rw [hixm]; omega
          rw [Nat.add_comm, hadd]
          apply (hm.1 _ _).1
          unfold pitch
          rw [stripBitMask_testBit h1 h2 (by omega)]
          simp [show ¬ hMax + 1 ≤ hMax by omega]
        · have hadd : idx + 1 = d * pitch + (ix + 1) := by unfold idx; omega
          rw [Nat.add_comm, hadd]
          have hhp : (((ix + 1 : ℕ) : ℤ) - (hOff : ℤ)) = h - (-1) := by omega
          rw [(hm.2 (ix + 1) d (by omega) hd).1, hhp]
      · simp only [↓reduceIte, Nat.testBit_shiftLeft]
        by_cases hdd : dd ≤ d
        · rw [decide_eq_true hdd, Bool.true_and]
          by_cases hin : 0 ≤ (ix : ℤ) - dh ∧ (ix : ℤ) - dh ≤ (hMax : ℤ)
          · set ix' : ℕ := ((ix : ℤ) - dh).toNat
            have hix'z : (ix' : ℤ) = (ix : ℤ) - dh := by omega
            have hix'le : ix' ≤ hMax := by omega
            have hle : k ≤ idx := by
              unfold idx
              have : dd * pitch ≤ d * pitch := Nat.mul_le_mul_right pitch hdd
              omega
            have hsub : idx - k = (d - dd) * pitch + ix' := by
              unfold idx
              have h1' : (d - dd) * pitch + dd * pitch = d * pitch := by
                rw [← Nat.add_mul, Nat.sub_add_cancel hdd]
              omega
            rw [decide_eq_true hle, Bool.true_and, hsub]
            have hh' : (ix' : ℤ) - (hOff : ℤ) = h - dh := by omega
            rw [(hm.2 ix' (d - dd) hix'le (by omega)).1, hh']
          · have hB0 : B (h - dh, d - dd) = false := by
              cases hv : B (h - dh, d - dd) with | false => rfl | true =>
                exfalso; have hs := hBsupp _ _ hv; omega
            rw [hB0]
            by_cases hle : k ≤ idx
            · rw [decide_eq_true hle, Bool.true_and]
              by_cases hlt0 : (ix : ℤ) - dh < 0
              · have hdgt : dd < d := by
                  by_contra h'
                  have hdeq : dd = d := by omega
                  unfold idx at hle; rw [← hdeq] at hle; omega
                set r : ℕ := ((pitch : ℤ) + (ix : ℤ) - dh).toNat
                have hr1 : hMax < r := by unfold r pitch; omega
                have hr2 : r < pitch := by unfold r pitch; omega
                have hsub : idx - k = (d - dd - 1) * pitch + r := by
                  unfold idx
                  have h1' : (d - dd - 1) * pitch + pitch + dd * pitch = d * pitch := by
                    have : (d - dd - 1) + 1 + dd = d := by omega
                    calc (d - dd - 1) * pitch + pitch + dd * pitch
                        = ((d - dd - 1) + 1 + dd) * pitch := by ring
                      _ = d * pitch := by rw [this]
                  omega
                rw [hsub]
                apply (hm.1 _ _).1
                unfold pitch
                rw [stripBitMask_testBit h1 h2 (by unfold pitch at hr2; exact hr2)]
                simp [show ¬ r ≤ hMax by omega]
              · set r : ℕ := ((ix : ℤ) - dh).toNat
                have hr1 : hMax < r := by unfold r; omega
                have hr2 : r < pitch := by unfold r pitch; omega
                have hsub : idx - k = (d - dd) * pitch + r := by
                  unfold idx
                  have h1' : (d - dd) * pitch + dd * pitch = d * pitch := by
                    rw [← Nat.add_mul, Nat.sub_add_cancel hdd]
                  omega
                rw [hsub]
                apply (hm.1 _ _).1
                unfold pitch
                rw [stripBitMask_testBit h1 h2 (by unfold pitch at hr2; exact hr2)]
                simp [show ¬ r ≤ hMax by omega]
            · simp [hle]
        · rw [decide_eq_false hdd, Bool.false_and]
          by_cases hle : k ≤ idx
          · exfalso
            unfold idx at hle
            have h1' : (d + 1) * pitch ≤ dd * pitch := Nat.mul_le_mul_right pitch (by omega)
            have h2' : (d + 1) * pitch = d * pitch + pitch := by ring
            omega
          · simp [hle]
    have hcnt_any :
        ((stripBitShifts c pitch).filter (fun s => (stripShiftMask st.1 mask s.1 s.2).testBit idx)).length =
          stripHitCount c B h d := by
      unfold stripHitCount
      set f : Bool × ℕ → Bool := fun s => (stripShiftMask st.1 mask s.1 s.2).testBit idx
      set g : ℤ × ℕ → Bool := fun m => decide (m.2 ≤ d) && B (h - m.1, d - m.2)
      rcases hc with rfl | rfl
      · unfold stripBitShifts stripMoves
        simp only [↓reduceIte]
        exact filter_cons_length_eq f g (hmove true 1 1 0 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) <|
          filter_cons_length_eq f g (hmove false 1 (-1) 0 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) <|
          filter_cons_length_eq f g (hmove true (pitch + 2) 2 1 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by push_cast; ring⟩))) <|
          filter_cons_length_eq f g (hmove true (pitch - 2) (-2) 1 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩))) <|
          filter_cons_length_eq f g (hmove true (3 * pitch + 2) 2 3 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by push_cast; ring⟩))) <|
          filter_cons_length_eq f g (hmove true (3 * pitch - 2) (-2) 3 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩))) <|
          filter_cons_length_eq f g (hmove true (4 * pitch + 1) 1 4 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by push_cast; ring⟩))) <|
          filter_cons_length_eq f g (hmove true (4 * pitch - 1) (-1) 4 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩))) rfl
      · unfold stripBitShifts stripMoves
        simp only [show ¬(3 = 2) by decide, ↓reduceIte]
        exact filter_cons_length_eq f g (hmove true 1 1 0 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) <|
          filter_cons_length_eq f g (hmove false 1 (-1) 0 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) <|
          filter_cons_length_eq f g (hmove true (2 * pitch + 3) 3 2 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by push_cast; ring⟩))) <|
          filter_cons_length_eq f g (hmove true (2 * pitch - 3) (-3) 2 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩))) <|
          filter_cons_length_eq f g (hmove true (4 * pitch + 3) 3 4 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by push_cast; ring⟩))) <|
          filter_cons_length_eq f g (hmove true (4 * pitch - 3) (-3) 4 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩))) <|
          filter_cons_length_eq f g (hmove true (6 * pitch + 1) 1 6 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by push_cast; ring⟩))) <|
          filter_cons_length_eq f g (hmove true (6 * pitch - 1) (-1) 6 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩))) rfl
    have hany : decide (1 ≤ stripHitCount c B h d) =
        (stripMoves c).any (fun m => decide (m.2 ≤ d) && B (h - m.1, d - m.2)) := by
      unfold stripHitCount
      by_cases ha : (stripMoves c).any (fun m => decide (m.2 ≤ d) && B (h - m.1, d - m.2)) = true
      · rw [ha]
        rw [List.any_eq_true] at ha
        obtain ⟨m, hm1, hm2⟩ := ha
        have hpos : 0 < ((stripMoves c).filter (fun m => decide (m.2 ≤ d) && B (h - m.1, d - m.2))).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hm1, hm2⟩)
        exact decide_eq_true (by omega)
      · have hf : (stripMoves c).any (fun m => decide (m.2 ≤ d) && B (h - m.1, d - m.2)) = false := by
          cases hv : (stripMoves c).any (fun m => decide (m.2 ≤ d) && B (h - m.1, d - m.2)) <;> simp_all
        rw [hf]
        have hempty : (stripMoves c).filter (fun m => decide (m.2 ≤ d) && B (h - m.1, d - m.2)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro m hm1 hm2
          have : (stripMoves c).any (fun m => decide (m.2 ≤ d) && B (h - m.1, d - m.2)) = true :=
            List.any_eq_true.mpr ⟨m, hm1, hm2⟩
          rw [hf] at this; exact Bool.noConfusion this
        rw [hempty]; decide
    unfold stepStripBits
    dsimp only
    have hfc := foldl_bit_count (fun s : Bool × ℕ => stripShiftMask st.1 mask s.1 s.2) idx (stripBitShifts c pitch) 0 0
    dsimp only at hfc
    rw [Nat.zero_testBit, Bool.false_or, Bool.false_and, Bool.false_or, hcnt_any] at hfc
    constructor
    · rw [testBit_birth_expr, hfc.1, hfc.2, hprev]
      unfold stripStepB
      simp only [hd, decide_true, Bool.true_and, hallt]
      set cnt := stripHitCount c B h d
      cases (decide (c ≤ d) && H (h, d - c))
      · by_cases h1c : cnt = 1
        · rw [h1c]; decide
        · by_cases h0c : cnt = 0
          · rw [h0c]; decide
          · have hge1 : 1 ≤ cnt := by omega
            have hge2 : 2 ≤ cnt := by omega
            simp [h1c, hge1, hge2]
      · simp
    · rw [Nat.testBit_or, hprev, hfc.1, hany]
      unfold stripStepH
      simp only [hd, decide_true, Bool.true_and, hallt]

def originStripBits (c : ℕ) : ℕ × ℕ :=
  iterStripBits c false 128 320 32 (1 <<< 128, 1 <<< 128)

/-- Extract the 49-bit patch for `side` (`isPos = true` -> +32 -> cols 136..184; `false` -> -32 -> cols 72..120)
    shifted to cols 0..48 in each row of stride `pitch`! -/
def placePatchNat (origH : ℕ) (isPos : Bool) (uIdx pitch : ℕ) : ℕ :=
  let srcBase := if isPos then 136 else 72
  let dstBase := uIdx - 24
  let mask49 := (1 <<< 49) - 1
  (List.range 25).foldl (fun acc d =>
    let rowBits := (origH >>> (d * 328 + srcBase)) &&& mask49
    acc ||| (rowBits <<< (d * pitch + dstBase))) 0

/-- Build initial `(B, H)` from a list of `(uIdx, isPos)` (where `uIdx = u + hOff ≥ 24`). -/
def buildSeedBitsNat (origH : ℕ) (wall : Bool) (hOff hMax : ℕ) (seeds : List (ℕ × Bool)) : ℕ × ℕ :=
  let pitch := hMax + 8
  let mask := stripBitMask wall hOff hMax
  let b := seeds.foldl (fun acc pr => acc ||| (1 <<< pr.1)) 0
  let h := seeds.foldl (fun acc pr => acc ||| placePatchNat origH pr.2 pr.1 pitch) 0
  (b &&& mask, h &&& mask)

/-- One final transition with the mark input cleared reads two
observables in parallel. The birth field detects exactly one hit.
The mark field detects at least one hit. Neither alters the real run. -/
def sense (c : ℕ) (z : ℕ × ℕ) (s : ℕ) : ℕ × ℕ :=
  stepStripBits c false 128 320 ((iterStripBits c false 128 320 s z).1, 0)

def older (c : ℕ) (z : ℕ × ℕ) (r : ℕ) : ℕ :=
  (sense c z (31-r)).2 <<< (c*r*328)

def ageCheck (c : ℕ) (z : ℕ × ℕ) (lo width : ℕ) : Bool :=
  let active := (sense c z 31).1
  let witnesses := (older c z 2 ||| older c z 4) ||| older c z 8
  let window := ((1 <<< width) - 1) <<< lo
  (List.range 24).all fun j =>
    let tests := (active >>> ((j+1)*328)) &&& window
    (tests &&& (witnesses >>> ((j+1)*328))) == tests

def Covered (c : ℕ) (B H : ℤ × ℕ → Bool) (h : ℤ) (d : ℕ) : Prop :=
  stripHitCount c (stripEvolve c false B H 31).1 h d = 1 →
    ∃ r : ℕ, (r = 2 ∨ r = 4 ∨ r = 8) ∧ c*r ≤ d ∧
      0 < stripHitCount c (stripEvolve c false B H (31-r)).1 h (d-c*r)

lemma ageCheck_sound {c : ℕ} (hc : c = 2 ∨ c = 3)
    {B H : ℤ × ℕ → Bool} {z : ℕ × ℕ} {lo width : ℕ}
    (hcheck : ageCheck c z lo width = true)
    (hsupp : ∀ h d, B (h, d) = true → d = 0 ∧ (h = 0 ∨ h = 64))
    (hstep : ∀ s ≤ 32, StripBitMatches false 128 320
      (stripEvolve c false B H s).1 (stripEvolve c false B H s).2
      (iterStripBits c false 128 320 s z))
    (h : ℤ) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 24)
    (hl : (lo:ℤ) ≤ h+128) (hr : h+128 < (lo:ℤ) + (width:ℤ))
    (hmx : h+128 ≤ 320) : Covered c B H h d := by
  let ix := (h+128).toNat
  have hi : ix ≤ 320 := by unfold ix; omega
  have hi' : (ix:ℤ) - ((128:ℕ):ℤ) = h := by unfold ix; omega
  have hread (s : ℕ) (hs : s ≤ 31) (e : ℕ) (he : e ≤ 24) :
      ((sense c z s).1.testBit (e * 328 + ix) = true ↔
        stripHitCount c (stripEvolve c false B H s).1 h e = 1) ∧
      ((sense c z s).2.testBit (e * 328 + ix) = true ↔
        0 < stripHitCount c (stripEvolve c false B H s).1 h e) := by
    have hm := hstep s (by omega)
    have hz : StripBitMatches false 128 320 (stripEvolve c false B H s).1
        (fun _ => false) ((iterStripBits c false 128 320 s z).1, 0) := by
      exact ⟨fun i f => ⟨(hm.1 i f).1,Nat.zero_testBit i⟩,
        fun x y hx hy => ⟨(hm.2 x y hx hy).1,Nat.zero_testBit _⟩⟩
    have reach : ∀ x y, (stripEvolve c false B H s).1 (x,y) = true →
        -((128:ℕ):ℤ)+3 ≤ x ∧ x ≤ ((320:ℕ):ℤ)-((128:ℕ):ℤ)-3 := by
      intro x y hb
      obtain ⟨u,hu,_,hu'⟩ := strip_B_reach hc false B H
        (fun x => x = 0 ∨ x = 64) hsupp s x y hb
      rw [abs_le] at hu'
      rcases hu with rfl|rfl <;> rcases hc with rfl|rfl <;> omega
    have got := (stepStripBits_sound hc false (by decide) (by decide) (by decide) hz reach).2 ix e hi he
    rw [hi',show (320:ℕ) + 8 = 328 by rfl] at got
    unfold sense
    constructor
    · rw [got.1]
      simp [stripStepB,stripAllowed,he]
    · rw [got.2]
      simp only [stripStepH, stripAllowed, he, decide_true, Bool.not_false, Bool.true_or,
        Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_or, List.any_eq_true]
      unfold stripHitCount
      constructor
      · rintro ⟨m,hm1,hm2⟩
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hm1, hm2⟩)
      · intro hp
        obtain ⟨m,hm'⟩ := List.exists_mem_of_length_pos hp
        exact ⟨m,(List.mem_filter.mp hm').1,(List.mem_filter.mp hm').2⟩
  have ho (r : ℕ) (hr' : (older c z r).testBit (d*328+ix) = true) :
      c*r ≤ d ∧ 0 < stripHitCount c (stripEvolve c false B H (31-r)).1 h (d-c*r) := by
    unfold older at hr'
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hr'
    obtain ⟨hle,hbit⟩ := hr'
    have hcr : c*r ≤ d := by omega
    rw [show d*328+ix-c*r*328 = (d-c*r)*328+ix by omega] at hbit
    exact ⟨hcr,(hread (31-r) (by omega) _ (by omega : d-c*r ≤ 24)).2.mp hbit⟩
  intro hone
  have recent := (hread 31 le_rfl d hd).1.mpr hone
  unfold ageCheck at hcheck
  have row := List.all_eq_true.mp hcheck (d-1) (List.mem_range.mpr (by omega))
  rw [beq_iff_eq, show d-1+1=d by omega] at row
  have hbit := congrArg (fun n : ℕ => n.testBit ix) row
  have win : ((((1:ℕ) <<< width) - 1) <<< lo).testBit ix = true := by
    rw [Nat.testBit_shiftLeft, testBit_pow2_sub_one, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq]
    unfold ix; omega
  rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,win,recent,
    Bool.true_and, Bool.true_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_or,
    Bool.or_eq_true,Bool.or_eq_true] at hbit
  rcases hbit with (h2|h4)|h8
  · exact ⟨2,Or.inl rfl,ho 2 h2⟩
  · exact ⟨4,Or.inr (Or.inl rfl),ho 4 h4⟩
  · exact ⟨8,Or.inr (Or.inr rfl),ho 8 h8⟩

/-- `sideCode`: 0 = absent, 1 = neg (-1), 2 = pos (+1). -/
def checkBarrier (c : ℕ) : Bool :=
  let orig := originStripBits c
  let origH := orig.2
  let origOk := orig.1 == ((1 <<< 96) ||| (1 <<< 160))
  let codes : List ℕ := [0, 1, 2]
  let bulkOk := codes.all fun lc =>
    codes.all fun rc =>
      let seeds :=
        (if lc == 0 then [] else [(128, lc == 2)]) ++
        (if rc == 0 then [] else [(192, rc == 2)])
      let st0 := buildSeedBitsNat origH false 128 320 seeds
      let st32 := iterStripBits c false 128 320 32 st0
      let hasL := lc != 0
      let hasR := rc != 0
      let hasMid := hasL != hasR
      -- On h in [0..64] (ix in [128..192]), d in [0..24]:
      let mask65 := (1 <<< 65) - 1
      let okB := (List.range 25).all fun d =>
        let rowB := (st32.1 >>> (d * 328 + 128)) &&& mask65
        rowB == (if hasMid && d == 0 then (1 <<< 32) else 0)
      let okH := if !hasMid then true else
        let wantPos := hasL
        let srcBase := if wantPos then 136 else 72
        let mask49 := (1 <<< 49) - 1
        (List.range 25).all fun d =>
          let gotRow := (st32.2 >>> (d * 328 + 136)) &&& mask49
          let wantRow := (origH >>> (d * 328 + srcBase)) &&& mask49
          gotRow == wantRow
      (okB && okH) && ageCheck c st0 128 65
  (origOk && bulkOk) && ageCheck c (1 <<< 128,1 <<< 128) 32 193

set_option maxHeartbeats 4000000 in
lemma barrier2_verified : checkBarrier 2 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma barrier3_verified : checkBarrier 3 = true := by decide +kernel

end BentStripBits

namespace BentExterior

open BentCore BentCorner BentStrip BentStripBits

lemma placePatchNat_testBit (origH : ℕ) (isPos : Bool) {uIdx pitch d ix : ℕ}
    (hu1 : 24 ≤ uIdx) (hu2 : uIdx + 24 < pitch) (hix : ix < pitch) :
    (placePatchNat origH isPos uIdx pitch).testBit (d * pitch + ix) =
      (decide (d ≤ 24) && decide (uIdx - 24 ≤ ix) && decide (ix ≤ uIdx + 24) &&
       origH.testBit (d * 328 + (if isPos then 136 else 72) + (ix - (uIdx - 24)))) := by
  unfold placePatchNat
  set srcBase := if isPos then 136 else 72
  set dstBase := uIdx - 24
  set mask49 := (1 <<< 49) - 1
  have hfold : ∀ (ls : List ℕ) (init idx : ℕ),
      (ls.foldl (fun acc d' =>
        let rowBits := (origH >>> (d' * 328 + srcBase)) &&& mask49
        acc ||| (rowBits <<< (d' * pitch + dstBase))) init).testBit idx =
      (init.testBit idx || ls.any (fun d' =>
        decide (d' * pitch + dstBase ≤ idx) &&
        ((origH >>> (d' * 328 + srcBase)) &&& mask49).testBit (idx - (d' * pitch + dstBase)))) := by
    intro ls
    induction ls with
    | nil => intro init idx; simp
    | cons d' rest ih =>
      intro init idx
      simp only [List.foldl_cons, List.any_cons]
      rw [ih, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_assoc]
  rw [hfold, Nat.zero_testBit, Bool.false_or]
  have hmask49 : ∀ k, mask49.testBit k = decide (k < 49) := by
    intro k; exact testBit_pow2_sub_one 49 k
  by_cases hc : d ≤ 24 ∧ dstBase ≤ ix ∧ ix ≤ uIdx + 24
  · simp only [hc.1, hc.2.1, hc.2.2, decide_true, Bool.true_and]
    cases hv : origH.testBit (d * 328 + srcBase + (ix - dstBase)) with
    | true =>
      rw [List.any_eq_true]
      refine ⟨d, List.mem_range.mpr (by omega), ?_⟩
      have hle : d * pitch + dstBase ≤ d * pitch + ix := by omega
      have hsub : d * pitch + ix - (d * pitch + dstBase) = ix - dstBase := by omega
      rw [decide_eq_true hle, Bool.true_and, hsub, Nat.testBit_and, Nat.testBit_shiftRight, hmask49]
      simp [hv, show ix - dstBase < 49 by omega]
    | false =>
      rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
      rcases hA with ⟨d', hd', hcond⟩
      rw [List.mem_range] at hd'
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and, Nat.testBit_shiftRight, hmask49] at hcond
      have hdeq : d' = d := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmul : (d' + 1) * pitch ≤ d * pitch := Nat.mul_le_mul_right pitch hlt
          have hexp : (d' + 1) * pitch = d' * pitch + pitch := by ring
          omega
        · have hmul : (d + 1) * pitch ≤ d' * pitch := Nat.mul_le_mul_right pitch hgt
          have hexp : (d + 1) * pitch = d * pitch + pitch := by ring
          omega
      subst d'
      have hsub : d * pitch + ix - (d * pitch + dstBase) = ix - dstBase := by omega
      rw [hsub, hv] at hcond; exact Bool.noConfusion hcond.2.1
  · have hrhs : (decide (d ≤ 24) && decide (dstBase ≤ ix) && decide (ix ≤ uIdx + 24) &&
        origH.testBit (d * 328 + srcBase + (ix - dstBase))) = false := by
      cases hval : (decide (d ≤ 24) && decide (dstBase ≤ ix) && decide (ix ≤ uIdx + 24)) with
      | false => simp
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
        exact (hc ⟨hval.1.1, hval.1.2, hval.2⟩).elim
    rw [hrhs, Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
    rcases hA with ⟨d', hd', hcond⟩
    rw [List.mem_range] at hd'
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and, Nat.testBit_shiftRight, hmask49] at hcond
    have hdeq : d' = d := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : (d' + 1) * pitch ≤ d * pitch := Nat.mul_le_mul_right pitch hlt
        have hexp : (d' + 1) * pitch = d' * pitch + pitch := by ring
        omega
      · have hmul : (d + 1) * pitch ≤ d' * pitch := Nat.mul_le_mul_right pitch hgt
        have hexp : (d + 1) * pitch = d * pitch + pitch := by ring
        omega
    subst d'
    exact hc ⟨by omega, by omega, by omega⟩

def knightListC3 : List Cell :=
  [(1, -2), (2, -1), (-1, -2), (2, 1), (-2, -1), (1, 2), (-2, 1), (-1, 2)]

lemma knightListC3_perm : knightListC3.Perm knightList := by decide

lemma any_cons_eq {α β : Type} (f : α → Bool) (g : β → Bool) {a : α} {b : β}
    {la : List α} {lb : List β} (h1 : f a = g b) (h2 : la.any f = lb.any g) :
    (a :: la).any f = (b :: lb).any g := by
  simp only [List.any_cons, h1, h2]

lemma list_any_eq_of_mem {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

lemma baseBH_symm (f : Cell → Cell) (hf0 : f (0, 0) = (0, 0))
    (hfadd : ∀ p q, f (p + q) = f p + f q)
    (hfinj : Function.Injective f)
    (hfperm : (knightList.map f).Perm knightList) :
    ∀ t p, (baseBH t).1 (f p) = (baseBH t).1 p ∧ (baseBH t).2 (f p) = (baseBH t).2 p := by
  intro t
  induction t with
  | zero =>
    intro p
    simp only [baseBH, evolve, originB]
    have hiff : f p = (0, 0) ↔ p = (0, 0) := by
      constructor
      · intro h; exact hfinj (h.trans hf0.symm)
      · rintro rfl; exact hf0
    simp [hiff]
  | succ t ih =>
    intro p
    have ihB : ∀ q, (baseBH t).1 (f q) = (baseBH t).1 q := fun q => (ih q).1
    have ihH : ∀ q, (baseBH t).2 (f q) = (baseBH t).2 q := fun q => (ih q).2
    have hcnt : hitCount (baseBH t).1 (f p) = hitCount (baseBH t).1 p := by
      unfold hitCount
      rw [← (hfperm.filter (fun d => (baseBH t).1 (f p + d))).length_eq,
          List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro d _
      change (baseBH t).1 (f p + f d) = (baseBH t).1 (p + d)
      rw [← hfadd, ihB]
    have hany : knightList.any (fun d => (baseBH t).1 (f p + d)) =
        knightList.any (fun d => (baseBH t).1 (p + d)) := by
      cases hv : knightList.any (fun d => (baseBH t).1 (p + d)) with
      | true =>
        rw [List.any_eq_true] at hv ⊢
        rcases hv with ⟨d, hd, hbd⟩
        refine ⟨f d, hfperm.subset (List.mem_map.mpr ⟨d, hd, rfl⟩), ?_⟩
        rw [← hfadd, ihB]; exact hbd
      | false =>
        rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
        rcases hA with ⟨d', hd', hbd'⟩
        have hm := hfperm.symm.subset hd'
        rw [List.mem_map] at hm
        rcases hm with ⟨d, hd, rfl⟩
        rw [← hfadd, ihB] at hbd'
        have : knightList.any (fun d => (baseBH t).1 (p + d)) = true :=
          List.any_eq_true.mpr ⟨d, hd, hbd'⟩
        rw [hv] at this; exact Bool.noConfusion this
    constructor
    · change (!((baseBH t).2 (f p)) && decide (hitCount (baseBH t).1 (f p) = 1)) =
        (!((baseBH t).2 p) && decide (hitCount (baseBH t).1 p = 1))
      rw [ihH, hcnt]
    · change ((baseBH t).2 (f p) || knightList.any (fun d => (baseBH t).1 (f p + d))) =
        ((baseBH t).2 p || knightList.any (fun d => (baseBH t).1 (p + d)))
      rw [ihH, hany]

lemma baseBH_sw (t : ℕ) (x y : ℤ) :
    (baseBH t).1 (y, x) = (baseBH t).1 (x, y) ∧ (baseBH t).2 (y, x) = (baseBH t).2 (x, y) :=
  baseBH_symm (fun p => (p.2, p.1)) rfl (fun _ _ => rfl)
    (fun ⟨a, b⟩ ⟨c, d⟩ h => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl) (by decide) t (x, y)

lemma baseBH_nx (t : ℕ) (x y : ℤ) :
    (baseBH t).1 (-x, y) = (baseBH t).1 (x, y) ∧ (baseBH t).2 (-x, y) = (baseBH t).2 (x, y) :=
  baseBH_symm (fun p => (-p.1, p.2)) (by simp)
    (fun _ _ => Prod.ext (by simp only [Prod.fst_add]; ring) rfl)
    (fun ⟨a, b⟩ ⟨c, d⟩ h => by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (by omega) h2)
    (by decide) t (x, y)

/-! ### Part 2: Exact bridge between `stripEvolve c false` and `baseBH` (`c = 2` and `c = 3`) -/

def stripOrigin : ℤ × ℕ → Bool := fun p => decide (p = (0, 0))

def baseStripB (c : ℕ) (t : ℕ) (p : ℤ × ℕ) : Bool :=
  if c = 2 then
    decide (p.2 ≤ 24) && (baseBH t).1 (2 * (t : ℤ) - (p.2 : ℤ), p.1)
  else
    decide (p.2 ≤ 24) && decide ((p.1 + (p.2 : ℤ) - 3 * (t : ℤ)) % 2 = 0) &&
      (baseBH t).1 ((p.1 + (p.2 : ℤ) - 3 * (t : ℤ)) / 2, (p.1 - (p.2 : ℤ) + 3 * (t : ℤ)) / 2)

def baseStripH (c : ℕ) (t : ℕ) (p : ℤ × ℕ) : Bool :=
  if c = 2 then
    decide (p.2 ≤ 24) && (baseBH t).2 (2 * (t : ℤ) - (p.2 : ℤ), p.1)
  else
    decide (p.2 ≤ 24) && decide ((p.1 + (p.2 : ℤ) - 3 * (t : ℤ)) % 2 = 0) &&
      (baseBH t).2 ((p.1 + (p.2 : ℤ) - 3 * (t : ℤ)) / 2, (p.1 - (p.2 : ℤ) + 3 * (t : ℤ)) / 2)

def knightListC2 : List Cell :=
  [(-2, -1), (-2, 1), (-1, -2), (-1, 2), (1, -2), (1, 2), (2, -1), (2, 1)]

lemma knightListC2_perm : knightListC2.Perm knightList := by decide

lemma strip_base_bridge {c : ℕ} (hc : c = 2 ∨ c = 3) (t : ℕ) :
    ∀ p : ℤ × ℕ,
      (stripEvolve c false stripOrigin stripOrigin t).1 p = baseStripB c t p ∧
      (stripEvolve c false stripOrigin stripOrigin t).2 p = baseStripH c t p := by
  induction t with
  | zero =>
    intro ⟨h, d⟩
    rcases hc with rfl | rfl
    · unfold stripEvolve baseStripB baseStripH stripOrigin baseBH evolve originB
      simp only [↓reduceIte, Nat.cast_zero, mul_zero, zero_sub]
      by_cases h0 : (h, d) = (0, 0)
      · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; decide
      · have hne : (-(d : ℤ), h) ≠ (0, 0) := by
          intro heq; rcases Prod.mk.inj heq with ⟨hd, hh⟩
          exact h0 (Prod.ext hh (by omega))
        simp [h0, hne]
    · unfold stripEvolve baseStripB baseStripH stripOrigin baseBH evolve originB
      simp only [show ¬(3 = 2) by decide, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero, add_zero]
      by_cases h0 : (h, d) = (0, 0)
      · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; decide
      · have hfalse : (decide (d ≤ 24) && decide ((h + (d : ℤ)) % 2 = 0) &&
            decide (((h + (d : ℤ)) / 2, (h - (d : ℤ)) / 2) = (0, 0))) = false := by
          cases h1 : decide (d ≤ 24) <;> cases h2 : decide ((h + (d : ℤ)) % 2 = 0)
          · simp
          · simp
          · simp
          · simp only [Bool.true_and, decide_eq_false_iff_not]
            rw [decide_eq_true_eq] at h2
            intro heq; rcases Prod.mk.inj heq with ⟨ha, hb⟩
            exact h0 (Prod.ext (by omega) (by omega))
        exact ⟨(decide_eq_false h0).trans hfalse.symm, (decide_eq_false h0).trans hfalse.symm⟩
  | succ t ih =>
    have ihB : (stripEvolve c false stripOrigin stripOrigin t).1 = baseStripB c t :=
      funext (fun p => (ih p).1)
    have ihH : (stripEvolve c false stripOrigin stripOrigin t).2 = baseStripH c t :=
      funext (fun p => (ih p).2)
    intro ⟨h, d⟩
    by_cases hd14 : d ≤ 24
    · rcases hc with rfl | rfl
      · -- c = 2
        set cell : Cell := (2 * ((t + 1 : ℕ) : ℤ) - (d : ℤ), h)
        have hnbr : ∀ (k : Cell) (dh : ℤ) (dd : ℕ),
            dh = -k.2 → (dd : ℤ) = 2 + k.1 →
            (baseBH t).1 (cell + k) = (decide (dd ≤ d) && baseStripB 2 t (h - dh, d - dd)) := by
          intro k dh dd hdh hdd
          unfold baseStripB
          simp only [↓reduceIte]
          by_cases hle : dd ≤ d
          · have hd14' : d - dd ≤ 24 := by omega
            simp only [hle, hd14', decide_true, Bool.true_and]
            apply congrArg (baseBH t).1; unfold cell; apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> omega
          · simp only [hle, decide_false, Bool.false_and]
            cases hv : (baseBH t).1 (cell + k) with
            | false => rfl
            | true =>
              exfalso
              have hbd := abs_le.mp (baseB_inD t _ hv).1
              unfold cell at hbd; simp only [Prod.fst_add] at hbd; push_cast at hbd; omega
        have hprev : (baseBH t).2 cell = (decide (2 ≤ d) && baseStripH 2 t (h, d - 2)) := by
          unfold baseStripH; simp only [↓reduceIte]
          by_cases h2 : 2 ≤ d
          · have hd14' : d - 2 ≤ 24 := by omega
            simp only [h2, hd14', decide_true, Bool.true_and]
            apply congrArg (baseBH t).2; unfold cell; apply Prod.ext <;> dsimp only; push_cast; omega
          · simp only [h2, decide_false, Bool.false_and]
            cases hv : (baseBH t).2 cell with
            | false => rfl
            | true =>
              exfalso
              have hbd := abs_le.mp (baseH_inD t _ hv).1
              unfold cell at hbd; dsimp only at hbd; push_cast at hbd; omega
        set f : Cell → Bool := fun k => (baseBH t).1 (cell + k)
        set g : ℤ × ℕ → Bool := fun m => decide (m.2 ≤ d) && baseStripB 2 t (h - m.1, d - m.2)
        have hcnt : stripHitCount 2 (baseStripB 2 t) h d = hitCount (baseBH t).1 cell := by
          unfold stripHitCount hitCount
          rw [← (knightListC2_perm.filter f).length_eq]
          unfold stripMoves knightListC2; simp only [↓reduceIte]
          symm
          exact filter_cons_length_eq f g (hnbr (-2, -1) 1 0 rfl rfl) <|
            filter_cons_length_eq f g (hnbr (-2, 1) (-1) 0 rfl rfl) <|
            filter_cons_length_eq f g (hnbr (-1, -2) 2 1 rfl rfl) <|
            filter_cons_length_eq f g (hnbr (-1, 2) (-2) 1 rfl rfl) <|
            filter_cons_length_eq f g (hnbr (1, -2) 2 3 rfl rfl) <|
            filter_cons_length_eq f g (hnbr (1, 2) (-2) 3 rfl rfl) <|
            filter_cons_length_eq f g (hnbr (2, -1) 1 4 rfl rfl) <|
            filter_cons_length_eq f g (hnbr (2, 1) (-1) 4 rfl rfl) rfl
        have hany : (stripMoves 2).any g = knightList.any f := by
          have hperm_any : knightListC2.any f = knightList.any f := by
            cases hv : knightList.any f with
            | true =>
              rw [List.any_eq_true] at hv ⊢
              rcases hv with ⟨x, hx, hfx⟩
              exact ⟨x, knightListC2_perm.symm.subset hx, hfx⟩
            | false =>
              rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
              rcases hA with ⟨x, hx, hfx⟩
              have : knightList.any f = true := List.any_eq_true.mpr ⟨x, knightListC2_perm.subset hx, hfx⟩
              rw [hv] at this; exact Bool.noConfusion this
          rw [← hperm_any]
          unfold stripMoves knightListC2; simp only [↓reduceIte]
          symm
          exact any_cons_eq f g (hnbr (-2, -1) 1 0 rfl rfl) <|
            any_cons_eq f g (hnbr (-2, 1) (-1) 0 rfl rfl) <|
            any_cons_eq f g (hnbr (-1, -2) 2 1 rfl rfl) <|
            any_cons_eq f g (hnbr (-1, 2) (-2) 1 rfl rfl) <|
            any_cons_eq f g (hnbr (1, -2) 2 3 rfl rfl) <|
            any_cons_eq f g (hnbr (1, 2) (-2) 3 rfl rfl) <|
            any_cons_eq f g (hnbr (2, -1) 1 4 rfl rfl) <|
            any_cons_eq f g (hnbr (2, 1) (-1) 4 rfl rfl) rfl
        dsimp only [f, g] at hany
        constructor
        · simp only [stripEvolve, stripStepB, ihB, ihH, stripAllowed, Bool.not_false, Bool.true_or,
            Bool.and_true, hd14, decide_true, Bool.true_and, ← hprev, hcnt]
          unfold baseStripB; simp only [↓reduceIte, hd14, decide_true, Bool.true_and]; rfl
        · simp only [stripEvolve, stripStepH, ihB, ihH, stripAllowed, Bool.not_false, Bool.true_or,
            Bool.and_true, hd14, decide_true, Bool.true_and, ← hprev, hany]
          unfold baseStripH; simp only [↓reduceIte, hd14, decide_true, Bool.true_and]; rfl
      · -- c = 3
        by_cases hpar : (h + (d : ℤ) - 3 * ((t + 1 : ℕ) : ℤ)) % 2 = 0
        · set cell : Cell :=
            ((h + (d : ℤ) - 3 * ((t + 1 : ℕ) : ℤ)) / 2, (h - (d : ℤ) + 3 * ((t + 1 : ℕ) : ℤ)) / 2)
          have hnbr : ∀ (k : Cell) (dh : ℤ) (dd : ℕ),
              dh = -(k.1 + k.2) → (dd : ℤ) = 3 - k.1 + k.2 →
              (baseBH t).1 (cell + k) = (decide (dd ≤ d) && baseStripB 3 t (h - dh, d - dd)) := by
            intro k dh dd hdh hdd
            unfold baseStripB; simp only [show ¬(3 = 2) by decide, ↓reduceIte]
            by_cases hle : dd ≤ d
            · have hd14' : d - dd ≤ 24 := by omega
              have hpar' : (h - dh + ((d - dd : ℕ) : ℤ) - 3 * (t : ℤ)) % 2 = 0 := by
                push_cast at hpar; omega
              simp only [hle, hd14', hpar', decide_true, Bool.true_and]
              apply congrArg (baseBH t).1; unfold cell
              apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast at hpar ⊢ <;> omega
            · simp only [hle, decide_false, Bool.false_and]
              cases hv : (baseBH t).1 (cell + k) with
              | false => rfl
              | true =>
                exfalso
                have hbd := (baseB_inD t _ hv).2.2
                have h1 := neg_le_abs (cell + k).1
                have h2 := le_abs_self (cell + k).2
                unfold cell at hbd h1 h2; simp only [Prod.fst_add, Prod.snd_add] at hbd h1 h2
                push_cast at hpar; omega
          have hprev : (baseBH t).2 cell = (decide (3 ≤ d) && baseStripH 3 t (h, d - 3)) := by
            unfold baseStripH; simp only [show ¬(3 = 2) by decide, ↓reduceIte]
            by_cases h3 : 3 ≤ d
            · have hd14' : d - 3 ≤ 24 := by omega
              have hpar' : (h + ((d - 3 : ℕ) : ℤ) - 3 * (t : ℤ)) % 2 = 0 := by
                push_cast at hpar; omega
              simp only [h3, hd14', hpar', decide_true, Bool.true_and]
              apply congrArg (baseBH t).2; unfold cell
              apply Prod.ext <;> dsimp only <;> push_cast at hpar ⊢ <;> omega
            · simp only [h3, decide_false, Bool.false_and]
              cases hv : (baseBH t).2 cell with
              | false => rfl
              | true =>
                exfalso
                have hbd := (baseH_inD t _ hv).2.2
                have h1 := neg_le_abs cell.1
                have h2 := le_abs_self cell.2
                unfold cell at hbd h1 h2; dsimp only at hbd h1 h2; push_cast at hpar; omega
          set f : Cell → Bool := fun k => (baseBH t).1 (cell + k)
          set g : ℤ × ℕ → Bool := fun m => decide (m.2 ≤ d) && baseStripB 3 t (h - m.1, d - m.2)
          have hcnt : stripHitCount 3 (baseStripB 3 t) h d = hitCount (baseBH t).1 cell := by
            unfold stripHitCount hitCount
            rw [← (knightListC3_perm.filter f).length_eq]
            unfold stripMoves knightListC3; simp only [show ¬(3 = 2) by decide, ↓reduceIte]
            symm
            exact filter_cons_length_eq f g (hnbr (1, -2) 1 0 rfl rfl) <|
              filter_cons_length_eq f g (hnbr (2, -1) (-1) 0 rfl rfl) <|
              filter_cons_length_eq f g (hnbr (-1, -2) 3 2 rfl rfl) <|
              filter_cons_length_eq f g (hnbr (2, 1) (-3) 2 rfl rfl) <|
              filter_cons_length_eq f g (hnbr (-2, -1) 3 4 rfl rfl) <|
              filter_cons_length_eq f g (hnbr (1, 2) (-3) 4 rfl rfl) <|
              filter_cons_length_eq f g (hnbr (-2, 1) 1 6 rfl rfl) <|
              filter_cons_length_eq f g (hnbr (-1, 2) (-1) 6 rfl rfl) rfl
          have hany : (stripMoves 3).any g = knightList.any f := by
            have hperm_any : knightListC3.any f = knightList.any f := by
              cases hv : knightList.any f with
              | true =>
                rw [List.any_eq_true] at hv ⊢
                rcases hv with ⟨x, hx, hfx⟩
                exact ⟨x, knightListC3_perm.symm.subset hx, hfx⟩
              | false =>
                rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
                rcases hA with ⟨x, hx, hfx⟩
                have : knightList.any f = true := List.any_eq_true.mpr ⟨x, knightListC3_perm.subset hx, hfx⟩
                rw [hv] at this; exact Bool.noConfusion this
            rw [← hperm_any]
            unfold stripMoves knightListC3; simp only [show ¬(3 = 2) by decide, ↓reduceIte]
            symm
            exact any_cons_eq f g (hnbr (1, -2) 1 0 rfl rfl) <|
              any_cons_eq f g (hnbr (2, -1) (-1) 0 rfl rfl) <|
              any_cons_eq f g (hnbr (-1, -2) 3 2 rfl rfl) <|
              any_cons_eq f g (hnbr (2, 1) (-3) 2 rfl rfl) <|
              any_cons_eq f g (hnbr (-2, -1) 3 4 rfl rfl) <|
              any_cons_eq f g (hnbr (1, 2) (-3) 4 rfl rfl) <|
              any_cons_eq f g (hnbr (-2, 1) 1 6 rfl rfl) <|
              any_cons_eq f g (hnbr (-1, 2) (-1) 6 rfl rfl) rfl
          dsimp only [f, g] at hany
          constructor
          · simp only [stripEvolve, stripStepB, ihB, ihH, stripAllowed, Bool.not_false, Bool.true_or,
              Bool.and_true, hd14, decide_true, Bool.true_and, ← hprev, hcnt]
            unfold baseStripB; simp only [show ¬(3 = 2) by decide, ↓reduceIte, hd14, hpar, decide_true, Bool.true_and]; rfl
          · simp only [stripEvolve, stripStepH, ihB, ihH, stripAllowed, Bool.not_false, Bool.true_or,
              Bool.and_true, hd14, decide_true, Bool.true_and, ← hprev, hany]
            unfold baseStripH; simp only [show ¬(3 = 2) by decide, ↓reduceIte, hd14, hpar, decide_true, Bool.true_and]; rfl
        · -- Parity mismatch: all predecessors have wrong parity -> both B and H are false!
          have hnoB : ∀ m ∈ stripMoves 3, (decide (m.2 ≤ d) && baseStripB 3 t (h - m.1, d - m.2)) = false := by
            intro m hm
            by_cases hmd : m.2 ≤ d
            · simp only [hmd, decide_true, Bool.true_and]
              unfold baseStripB; simp only [show ¬(3 = 2) by decide, ↓reduceIte]
              have hm_odd : (m.1 + (m.2 : ℤ)) % 2 ≠ 0 := by
                simp only [stripMoves, show ¬(3 = 2) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              have hpar' : ¬ ((h - m.1 + ((d - m.2 : ℕ) : ℤ) - 3 * (t : ℤ)) % 2 = 0) := by
                push_cast at hpar; omega
              simp [hpar']
            · simp [hmd]
          have hcnt0 : stripHitCount 3 (baseStripB 3 t) h d = 0 := by
            unfold stripHitCount
            have : (stripMoves 3).filter (fun m => decide (m.2 ≤ d) && baseStripB 3 t (h - m.1, d - m.2)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro m hm ht; rw [hnoB m hm] at ht; exact Bool.noConfusion ht
            rw [this]; rfl
          have hany0 : (stripMoves 3).any (fun m => decide (m.2 ≤ d) && baseStripB 3 t (h - m.1, d - m.2)) = false := by
            rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
            rcases hA with ⟨m, hm, ht⟩; rw [hnoB m hm] at ht; exact Bool.noConfusion ht
          have hprev0 : (decide (3 ≤ d) && baseStripH 3 t (h, d - 3)) = false := by
            by_cases h3 : 3 ≤ d
            · simp only [h3, decide_true, Bool.true_and]
              unfold baseStripH; simp only [show ¬(3 = 2) by decide, ↓reduceIte]
              have hpar' : ¬ ((h + ((d - 3 : ℕ) : ℤ) - 3 * (t : ℤ)) % 2 = 0) := by
                push_cast at hpar; omega
              simp [hpar']
            · simp [h3]
          constructor
          · simp only [stripEvolve, stripStepB, ihB, ihH, hcnt0, show decide (0 = 1) = false from rfl, Bool.and_false]
            unfold baseStripB; simp only [show ¬(3 = 2) by decide, ↓reduceIte, hpar, decide_false, Bool.and_false, Bool.false_and]
          · simp only [stripEvolve, stripStepH, ihB, ihH, hany0, hprev0, Bool.or_false, Bool.and_false]
            unfold baseStripH; simp only [show ¬(3 = 2) by decide, ↓reduceIte, hpar, decide_false, Bool.and_false, Bool.false_and]
    · constructor
      · simp only [stripEvolve, stripStepB, hd14, decide_false, Bool.false_and]
        unfold baseStripB; split_ifs <;> simp [hd14]
      · simp only [stripEvolve, stripStepH, hd14, decide_false, Bool.false_and]
        unfold baseStripH; split_ifs <;> simp [hd14]

/-! ### Part 3: Block-32 Patch Calculus, Tight Causal Cone, and Pascal Parity -/

def patchH (c : ℕ) (isPos : Bool) (h : ℤ) (d : ℕ) : Bool :=
  if -24 ≤ h ∧ h ≤ 24 ∧ d ≤ 24 then
    (originStripBits c).2.testBit (d * 328 + (h + if isPos then 160 else 96).toNat)
  else false

lemma originStripBits_matches {c : ℕ} (hc : c = 2 ∨ c = 3) :
    ∀ s ≤ 32, StripBitMatches false 128 320
      (stripEvolve c false stripOrigin stripOrigin s).1
      (stripEvolve c false stripOrigin stripOrigin s).2
      (iterStripBits c false 128 320 s (1 <<< 128, 1 <<< 128)) := by
  intro s hs
  induction s with
  | zero =>
    constructor
    · intro i hi
      have hne : i ≠ 128 := by
        rintro rfl
        have hm : (stripBitMask false 128 320).testBit 128 = true := by
          have := stripBitMask_testBit (wall := false) (hOff := 128) (hMax := 320) (d := 0) (ix := 128)
            (by decide) (by decide) (by decide)
          simpa [stripAllowed] using this
        rw [hm] at hi; exact Bool.noConfusion hi
      have h0 : (1 <<< 128).testBit i = false := by
        rw [Nat.testBit_shiftLeft, testBit_one_eq_decide]
        by_cases hle : 128 ≤ i
        · have : i - 128 ≠ 0 := by omega
          simp [hle, this]
        · simp [hle]
      exact ⟨h0, h0⟩
    · intro ix d hix hd
      have heq : (1 <<< 128).testBit (d * 328 + ix) = stripOrigin ((ix : ℤ) - 128, d) := by
        rw [Nat.testBit_shiftLeft, testBit_one_eq_decide]; unfold stripOrigin
        by_cases h0 : d = 0 ∧ ix = 128
        · rcases h0 with ⟨rfl, rfl⟩; decide
        · have hne1 : d * 328 + ix ≠ 128 := by omega
          have hne2 : ((ix : ℤ) - 128, d) ≠ (0, 0) := by
            intro h; rcases Prod.mk.inj h with ⟨hx, hy⟩; exact h0 ⟨hy, by omega⟩
          by_cases hle : 128 ≤ d * 328 + ix
          · have : d * 328 + ix - 128 ≠ 0 := by omega
            simp [hle, this, hne2]
          · simp [hle, hne2]
      exact ⟨heq, heq⟩
  | succ s ih =>
    have hiter : iterStripBits c false 128 320 (s + 1) (1 <<< 128, 1 <<< 128) =
        stepStripBits c false 128 320 (iterStripBits c false 128 320 s (1 <<< 128, 1 <<< 128)) := by
      have := iterStripBits_add c false 128 320 s 1 (1 <<< 128, 1 <<< 128)
      simpa [iterStripBits] using this
    rw [hiter]
    apply stepStripBits_sound hc false (by decide) (by decide) (by decide) (ih (by omega))
    intro h d hb
    obtain ⟨u, hu, _, h2⟩ := strip_B_reach hc false stripOrigin stripOrigin
      (fun x => x = 0) (fun h' d' hb' => by
        unfold stripOrigin at hb'; rw [decide_eq_true_eq] at hb'
        rcases Prod.mk.inj hb' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) s h d hb
    subst hu; simp only [sub_zero] at h2; rw [abs_le] at h2
    rcases hc with rfl | rfl <;> omega

lemma buildSeedBitsNat_matches (c : ℕ) (wall : Bool) {hOff hMax : ℕ}
    (h1 : 24 ≤ hOff) (h2 : hOff ≤ hMax) (_h3 : 48 ≤ hMax)
    (seeds : List (ℕ × Bool))
    (hseeds : ∀ pr ∈ seeds, 24 ≤ pr.1 ∧ pr.1 + 24 ≤ hMax)
    (_hsep : ∀ p1 ∈ seeds, ∀ p2 ∈ seeds, p1 ≠ p2 → (p1.1 : ℤ) + 49 ≤ (p2.1 : ℤ) ∨ (p2.1 : ℤ) + 49 ≤ (p1.1 : ℤ))
    (B0 H0 : ℤ × ℕ → Bool)
    (hB0 : ∀ ix d, ix ≤ hMax → d ≤ 24 → stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = true →
      B0 ((ix : ℤ) - (hOff : ℤ), d) = (decide (d = 0) && seeds.any (fun pr => decide (pr.1 = ix))))
    (hH0 : ∀ ix d, ix ≤ hMax → d ≤ 24 → stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = true →
      H0 ((ix : ℤ) - (hOff : ℤ), d) =
        seeds.any (fun pr => patchH c pr.2 ((ix : ℤ) - (pr.1 : ℤ)) d))
    (hBwall : ∀ ix d, ix ≤ hMax → d ≤ 24 → stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = false →
      B0 ((ix : ℤ) - (hOff : ℤ), d) = false)
    (hHwall : ∀ ix d, ix ≤ hMax → d ≤ 24 → stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = false →
      H0 ((ix : ℤ) - (hOff : ℤ), d) = false) :
    StripBitMatches wall hOff hMax B0 H0 (buildSeedBitsNat (originStripBits c).2 wall hOff hMax seeds) := by
  clear _hsep
  constructor
  · intro i hi; unfold buildSeedBitsNat; simp [Nat.testBit_and, hi]
  · intro ix d hix hd
    set pitch := hMax + 8
    by_cases hall : stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = false
    · have hmf : (stripBitMask wall hOff hMax).testBit (d * pitch + ix) = false := by
        unfold pitch; rw [stripBitMask_testBit (by omega) h2 (by omega)]; simp [hall]
      unfold buildSeedBitsNat
      dsimp only
      rw [Nat.testBit_and, Nat.testBit_and, hmf, Bool.and_false, Bool.and_false]
      exact ⟨(hBwall ix d hix hd hall).symm, (hHwall ix d hix hd hall).symm⟩
    · have hallt : stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = true := by
        cases hv : stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) <;> simp_all
      have hmt : (stripBitMask wall hOff hMax).testBit (d * pitch + ix) = true := by
        unfold pitch; rw [stripBitMask_testBit (by omega) h2 (by omega)]; simp [hd, hix, hallt]
      unfold buildSeedBitsNat; dsimp only
      rw [Nat.testBit_and, Nat.testBit_and, hmt, Bool.and_true, Bool.and_true]
      have hfoldB : ∀ (ls : List (ℕ × Bool)) (init : ℕ),
          (ls.foldl (fun acc pr => acc ||| (1 <<< pr.1)) init).testBit (d * pitch + ix) =
            (init.testBit (d * pitch + ix) || ls.any (fun pr => decide (d * pitch + ix = pr.1))) := by
        intro ls
        induction ls with
        | nil => intro init; simp
        | cons pr rest ih =>
          intro init; simp only [List.foldl_cons, List.any_cons]
          rw [ih, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_one_eq_decide]
          have hbit : (decide (pr.1 ≤ d * pitch + ix) && decide (d * pitch + ix - pr.1 = 0)) =
              decide (d * pitch + ix = pr.1) := by
            by_cases he : d * pitch + ix = pr.1
            · rw [he]; simp
            · by_cases hle : pr.1 ≤ d * pitch + ix
              · have : d * pitch + ix - pr.1 ≠ 0 := by omega
                simp [he, hle, this]
              · simp [he, hle]
          rw [hbit, Bool.or_assoc]
      have hfoldH : ∀ (ls : List (ℕ × Bool)) (init : ℕ),
          (∀ pr ∈ ls, 24 ≤ pr.1 ∧ pr.1 + 24 ≤ hMax) →
          (ls.foldl (fun acc pr => acc ||| placePatchNat (originStripBits c).2 pr.2 pr.1 pitch) init).testBit (d * pitch + ix) =
            (init.testBit (d * pitch + ix) || ls.any (fun pr => patchH c pr.2 ((ix : ℤ) - (pr.1 : ℤ)) d)) := by
        intro ls
        induction ls with
        | nil => intro init _; simp
        | cons pr rest ih =>
          intro init hls
          simp only [List.foldl_cons, List.any_cons]
          rw [ih _ (fun x hx => hls x (List.mem_cons_of_mem pr hx)), Nat.testBit_or]
          have hpr := hls pr List.mem_cons_self
          rw [placePatchNat_testBit _ _ hpr.1 (by unfold pitch; omega) (by unfold pitch; omega)]
          have hpat : (decide (d ≤ 24) && decide (pr.1 - 24 ≤ ix) && decide (ix ≤ pr.1 + 24) &&
              (originStripBits c).2.testBit (d * 328 + (if pr.2 then 136 else 72) + (ix - (pr.1 - 24)))) =
              patchH c pr.2 ((ix : ℤ) - (pr.1 : ℤ)) d := by
            unfold patchH
            by_cases hwin : -24 ≤ (ix : ℤ) - (pr.1 : ℤ) ∧ (ix : ℤ) - (pr.1 : ℤ) ≤ 24
            · have h1' : pr.1 - 24 ≤ ix ∧ ix ≤ pr.1 + 24 := by omega
              simp only [hd, hwin.1, hwin.2, h1'.1, h1'.2, and_self, decide_true, Bool.true_and, ↓reduceIte]
              refine congrArg (Nat.testBit (originStripBits c).2) ?_; cases pr.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
            · have h2' : ¬ (pr.1 - 24 ≤ ix ∧ ix ≤ pr.1 + 24) := by omega
              have hcond : ¬ (-24 ≤ (ix : ℤ) - (pr.1 : ℤ) ∧ (ix : ℤ) - (pr.1 : ℤ) ≤ 24 ∧ d ≤ 24) := by omega
              rw [if_neg hcond]
              by_cases ha : pr.1 - 24 ≤ ix <;> by_cases hb : ix ≤ pr.1 + 24 <;> simp_all
          rw [hpat, Bool.or_assoc]
      constructor
      · rw [hfoldB, Nat.zero_testBit, Bool.false_or, hB0 ix d hix hd hallt]
        by_cases hd0 : d = 0
        · subst hd0; simp only [zero_mul, zero_add, decide_true, Bool.true_and]
          apply list_any_eq_of_mem; intro pr _; simp [eq_comm]
        · simp only [hd0, decide_false, Bool.false_and, Bool.eq_false_iff]
          intro hA; rw [List.any_eq_true] at hA
          rcases hA with ⟨pr, hpr, heq⟩
          rw [decide_eq_true_eq] at heq
          have hpb := (hseeds pr hpr).2
          have h1' : 1 * pitch ≤ d * pitch := Nat.mul_le_mul_right pitch (by omega)
          unfold pitch at h1' heq; omega
      · rw [hfoldH seeds 0 hseeds, Nat.zero_testBit, Bool.false_or, hH0 ix d hix hd hallt]

lemma strip_block_two_seed_local {c : ℕ} (hc : c = 2 ∨ c = 3)
    (B0 H0 B0' H0' : ℤ × ℕ → Bool)
    (hB0' : ∀ (h : ℤ) (d : ℕ), B0' (h, d) = true → d = 0 ∧ (h = 0 ∨ h = 64))
    (hBeq : ∀ (h : ℤ) (d : ℕ), d ≤ 24 → -56 + (d : ℤ) ≤ h → h ≤ 120 - (d : ℤ) → B0 (h, d) = B0' (h, d))
    (hHeq : ∀ (h : ℤ) (d : ℕ), d ≤ 24 → -27 ≤ h → h ≤ 91 → H0 (h, d) = H0' (h, d)) :
    ∀ (s : ℕ), s ≤ 32 → ∀ (h : ℤ) (d : ℕ), d ≤ 24 →
      -56 + (s : ℤ) + (d : ℤ) ≤ h → h ≤ 120 - (s : ℤ) - (d : ℤ) →
      (stripEvolve c false B0 H0 s).1 (h, d) = (stripEvolve c false B0' H0' s).1 (h, d) ∧
      ((d < c * s ∨ (-27 ≤ h ∧ h ≤ 91)) →
        (stripEvolve c false B0 H0 s).2 (h, d) = (stripEvolve c false B0' H0' s).2 (h, d)) := by
  intro s hs
  induction s with
  | zero =>
    intro h d hd h1 h2
    simp only [Nat.cast_zero, add_zero, sub_zero] at h1 h2
    refine ⟨hBeq h d hd h1 h2, fun hcond => ?_⟩
    rcases hcond with hlt | ⟨hl, hr⟩
    · simp at hlt
    · exact hHeq h d hd hl hr
  | succ s ih =>
    intro h d hd h1 h2
    have ihs := ih (by omega)
    have hBprev : ∀ m ∈ stripMoves c, m.2 ≤ d →
        (stripEvolve c false B0 H0 s).1 (h - m.1, d - m.2) =
        (stripEvolve c false B0' H0' s).1 (h - m.1, d - m.2) := by
      intro m hm hmd
      obtain ⟨mb1, _, _⟩ := stripMoves_bounds hc hm
      have hm1 := abs_le.mp mb1
      have hdcast : ((d - m.2 : ℕ) : ℤ) = (d : ℤ) - (m.2 : ℤ) := Nat.cast_sub hmd
      exact (ihs (h - m.1) (d - m.2) (by omega) (by rw [hdcast]; push_cast at h1; omega)
        (by rw [hdcast]; push_cast at h2; omega)).1
    have hcnt : stripHitCount c (stripEvolve c false B0 H0 s).1 h d =
        stripHitCount c (stripEvolve c false B0' H0' s).1 h d := by
      unfold stripHitCount; congr 1; apply List.filter_congr
      intro m hm; by_cases hmd : m.2 ≤ d
      · simp only [hmd, decide_true, Bool.true_and]; exact hBprev m hm hmd
      · simp [hmd]
    have hany : (stripMoves c).any (fun m => decide (m.2 ≤ d) && (stripEvolve c false B0 H0 s).1 (h - m.1, d - m.2)) =
        (stripMoves c).any (fun m => decide (m.2 ≤ d) && (stripEvolve c false B0' H0' s).1 (h - m.1, d - m.2)) := by
      apply list_any_eq_of_mem
      intro m hm; by_cases hmd : m.2 ≤ d
      · simp only [hmd, decide_true, Bool.true_and]; exact hBprev m hm hmd
      · simp [hmd]
    constructor
    · simp only [stripEvolve, stripStepB, stripAllowed, Bool.not_false, Bool.true_or, Bool.and_true,
        hd, decide_true, Bool.true_and, hcnt]
      by_cases hhit : stripHitCount c (stripEvolve c false B0' H0' s).1 h d = 1
      · by_cases hcd : c ≤ d
        · have hpos : 0 < ((stripMoves c).filter
              (fun m => decide (m.2 ≤ d) && (stripEvolve c false B0' H0' s).1 (h - m.1, d - m.2))).length := by
            unfold stripHitCount at hhit; omega
          obtain ⟨m, hm⟩ := List.exists_mem_of_length_pos hpos
          rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hm
          obtain ⟨u, hu, _, hu2⟩ := strip_B_reach hc false B0' H0' (fun x => x = 0 ∨ x = 64) hB0' s _ _ hm.2.2
          obtain ⟨_, mb2, _⟩ := stripMoves_bounds hc hm.1
          have htri : |h - u| ≤ |(h - m.1) - u| + |m.1| := by
            have : h - u = ((h - m.1) - u) + m.1 := by ring
            rw [this]; exact abs_add_le _ _
          have hdist : |h - u| ≤ (c : ℤ) * ((s + 1 : ℕ) : ℤ) := by push_cast; linarith
          have hdcast : ((d - c : ℕ) : ℤ) = (d : ℤ) - (c : ℤ) := Nat.cast_sub hcd
          have hHprev : (stripEvolve c false B0 H0 s).2 (h, d - c) =
              (stripEvolve c false B0' H0' s).2 (h, d - c) := by
            apply (ihs h (d - c) (by omega)
              (by rw [hdcast]; push_cast at h1; rcases hc with rfl | rfl <;> omega)
              (by rw [hdcast]; push_cast at h2; rcases hc with rfl | rfl <;> omega)).2
            by_cases hlt : d - c < c * s
            · exact Or.inl hlt
            · right
              have hle14 : (c : ℤ) * ((s + 1 : ℕ) : ℤ) ≤ 24 := by push_cast; rcases hc with rfl | rfl <;> omega
              have hbd := abs_le.mp (le_trans hdist hle14)
              rcases hu with rfl | rfl <;> omega
          rw [hHprev]
        · simp [hcd]
      · simp [hhit]
    · intro hcond
      simp only [stripEvolve, stripStepH, stripAllowed, Bool.not_false, Bool.true_or, Bool.and_true,
        hd, decide_true, Bool.true_and, hany]
      by_cases hcd : c ≤ d
      · have hdcast : ((d - c : ℕ) : ℤ) = (d : ℤ) - (c : ℤ) := Nat.cast_sub hcd
        have hHprev : (stripEvolve c false B0 H0 s).2 (h, d - c) =
            (stripEvolve c false B0' H0' s).2 (h, d - c) := by
          apply (ihs h (d - c) (by omega)
            (by rw [hdcast]; push_cast at h1; rcases hc with rfl | rfl <;> omega)
            (by rw [hdcast]; push_cast at h2; rcases hc with rfl | rfl <;> omega)).2
          rcases hcond with hlt | hmid
          · left
            have : c * (s + 1) = c * s + c := by ring
            omega
          · exact Or.inr hmid
        rw [hHprev]
      · simp [hcd]

lemma patch_window_index (d : ℕ) (u : ℤ) (p : Bool) (hu : -24 ≤ u) :
    d*328 + (if p then 136 else 72) + (u+24).toNat =
      d*328 + (u + if p then 160 else 96).toNat := by
  cases p <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

/-- Unpack `bulkOk` from `barrier2_verified` / `barrier3_verified` for a two-seed configuration on `{0, 64}`! -/
lemma strip_two_seed_32 {c : ℕ} (hc : c = 2 ∨ c = 3) (lc rc : ℕ) (hlc : lc ≤ 2) (hrc : rc ≤ 2) :
    let B0 : ℤ × ℕ → Bool := fun p =>
      decide (p.2 = 0) && ((decide (lc ≠ 0) && decide (p.1 = 0)) || (decide (rc ≠ 0) && decide (p.1 = 64)))
    let H0 : ℤ × ℕ → Bool := fun p =>
      (decide (lc ≠ 0) && patchH c (decide (lc = 2)) p.1 p.2) ||
      (decide (rc ≠ 0) && patchH c (decide (rc = 2)) (p.1 - 64) p.2)
    let st32 := stripEvolve c false B0 H0 32
    let hasMid : Bool := xor (decide (lc ≠ 0)) (decide (rc ≠ 0))
    (∀ h : ℤ, 0 ≤ h → h ≤ 64 → ∀ d ≤ 24,
      st32.1 (h, d) = (hasMid && decide (d = 0) && decide (h = 32))) ∧
    (hasMid = true → ∀ u : ℤ, -24 ≤ u → u ≤ 24 → ∀ d ≤ 24,
      st32.2 (32 + u, d) = patchH c (decide (lc ≠ 0)) u d) ∧
    (∀ h : ℤ, 0 ≤ h → h ≤ 64 → ∀ d, 1 ≤ d → d ≤ 24 → Covered c B0 H0 h d) := by

  intro B0 H0 st32 hasMid
  have hbar : checkBarrier c = true := by
    rcases hc with rfl | rfl
    · exact barrier2_verified
    · exact barrier3_verified
  unfold checkBarrier at hbar
  simp only [Bool.and_eq_true] at hbar
  have hbulk := hbar.1.2
  have hlc_mem : lc ∈ ([0, 1, 2] : List ℕ) := by interval_cases lc <;> decide
  have hrc_mem : rc ∈ ([0, 1, 2] : List ℕ) := by interval_cases rc <;> decide
  have h1 := List.all_eq_true.mp hbulk lc hlc_mem
  have hs2 := List.all_eq_true.mp h1 rc hrc_mem

  rw [Bool.and_eq_true] at hs2
  obtain ⟨h2,age⟩ := hs2

  simp only [Bool.and_eq_true] at h2
  clear hbar hbulk h1
  set seeds : List (ℕ × Bool) :=
    (if (lc == 0) = true then [] else [(128, lc == 2)]) ++
    (if (rc == 0) = true then [] else [(192, rc == 2)])
  set st0 := buildSeedBitsNat (originStripBits c).2 false 128 320 seeds
  have hm0 : StripBitMatches false 128 320 B0 H0 st0 := by
    apply buildSeedBitsNat_matches c false (by decide) (by decide) (by decide) seeds
    · intro pr hpr; unfold seeds at hpr
      rcases List.mem_append.mp hpr with hL | hR
      · split_ifs at hL <;> simp at hL; rcases hL with rfl; dsimp only; omega
      · split_ifs at hR <;> simp at hR; rcases hR with rfl; dsimp only; omega
    · intro p1 hp1 p2 hp2 hne; unfold seeds at hp1 hp2
      rcases List.mem_append.mp hp1 with hL1 | hR1 <;> rcases List.mem_append.mp hp2 with hL2 | hR2
      · split_ifs at hL1 hL2 <;> simp at hL1 hL2; subst hL1; subst hL2; exact (hne rfl).elim
      · split_ifs at hL1 hR2 <;> simp at hL1 hR2; subst hL1; subst hR2; dsimp only; omega
      · split_ifs at hR1 hL2 <;> simp at hR1 hL2; subst hR1; subst hL2; dsimp only; omega
      · split_ifs at hR1 hR2 <;> simp at hR1 hR2; subst hR1; subst hR2; exact (hne rfl).elim
    · intro ix d _ _ _
      unfold B0 seeds
      by_cases hL : lc = 0 <;> by_cases hR : rc = 0 <;> simp [hL, hR]
      · congr 1; apply decide_eq_decide.mpr; omega
      · congr 1; apply decide_eq_decide.mpr; omega
      · congr 1; congr 1 <;> (apply decide_eq_decide.mpr; omega)
    · intro ix d _ _ _
      unfold H0 seeds
      by_cases hL : lc = 0 <;> by_cases hR : rc = 0 <;> simp [hL, hR]
      · have heq : ((ix : ℤ) - 128 - 64) = (ix : ℤ) - 192 := by ring
        rw [heq]; rfl
      · rfl
      · have heq : ((ix : ℤ) - 128 - 64) = (ix : ℤ) - 192 := by ring
        rw [heq]; rfl
    · intro _ _ _ _ hall; simp [stripAllowed] at hall
    · intro _ _ _ _ hall; simp [stripAllowed] at hall

  have hstep : ∀ s ≤ 32, StripBitMatches false 128 320
      (stripEvolve c false B0 H0 s).1 (stripEvolve c false B0 H0 s).2
      (iterStripBits c false 128 320 s st0) := by
    intro s hs
    induction s with
    | zero => exact hm0
    | succ s ih =>
      have hiter : iterStripBits c false 128 320 (s + 1) st0 =
          stepStripBits c false 128 320 (iterStripBits c false 128 320 s st0) := by
        have := iterStripBits_add c false 128 320 s 1 st0; simpa [iterStripBits] using this
      rw [hiter]
      apply stepStripBits_sound hc false (by decide) (by decide) (by decide) (ih (by omega))
      intro h d hb
      obtain ⟨u, hu, _, h2'⟩ := strip_B_reach hc false B0 H0 (fun x => x = 0 ∨ x = 64)
        (fun h' d' hb' => by
          unfold B0 at hb'
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb'
          exact ⟨hb'.1, hb'.2.imp (fun h => h.2) (fun h => h.2)⟩) s h d hb
      rw [abs_le] at h2'
      rcases hc with rfl | rfl <;> rcases hu with rfl | rfl <;> omega

  have hm32 := hstep 32 le_rfl

  have hmid_eq : ((lc != 0) != (rc != 0)) = hasMid := by
    have hlc' : lc = 0 ∨ lc = 1 ∨ lc = 2 := by omega
    have hrc' : rc = 0 ∨ rc = 1 ∨ rc = 2 := by omega
    unfold hasMid
    rcases hlc' with rfl | rfl | rfl <;> rcases hrc' with rfl | rfl | rfl <;> decide

  refine ⟨?_,?_,?_⟩

  · intro h hh1 hh2 d hd
    have hd_ok := List.all_eq_true.mp h2.1 d (List.mem_range.mpr (by omega))
    rw [beq_iff_eq] at hd_ok
    set ix : ℕ := (h + 128).toNat
    have hix_le : ix ≤ 320 := by unfold ix; omega
    have hix_sub : ix - 128 < 65 := by unfold ix; omega
    have hbit := congrArg (fun n => n.testBit (ix - 128)) hd_ok
    rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_pow2_sub_one, decide_eq_true hix_sub, Bool.and_true] at hbit
    have hidx : d * 328 + 128 + (ix - 128) = d * 328 + ix := by unfold ix; omega
    rw [hidx, (hm32.2 ix d hix_le hd).1] at hbit
    have hh_eq : (ix : ℤ) - ((128 : ℕ) : ℤ) = h := by unfold ix; omega
    rw [hh_eq] at hbit
    rw [hbit, hmid_eq]
    by_cases hcond : hasMid = true ∧ d = 0
    · rcases hcond with ⟨hm, rfl⟩
      simp only [hm, beq_self_eq_true, and_self, ↓reduceIte, decide_true, Bool.true_and]
      rw [Nat.testBit_shiftLeft, testBit_one_eq_decide]
      by_cases h16 : h = 32
      · subst h16; have : ix - 128 = 32 := by unfold ix; omega
        rw [this]; decide
      · have hne : ix - 128 ≠ 32 := by unfold ix; omega
        by_cases hle : 32 ≤ ix - 128
        · have : ix - 128 - 32 ≠ 0 := by omega
          simp [hle, this, h16]
        · simp [hle, h16]
    · have hf : ¬ (hasMid = true ∧ (d == 0) = true) := by
        intro ⟨ha, hb⟩; exact hcond ⟨ha, beq_iff_eq.mp hb⟩
      rw [if_neg hf, Nat.zero_testBit]
      cases hm : hasMid with
      | false => rfl
      | true =>
        have hd0 : d ≠ 0 := fun h0 => hcond ⟨hm, h0⟩
        simp only [Bool.true_and, hd0, decide_false, Bool.false_and]
  · intro hmid u hu1 hu2 d hd
    have hHok := h2.2
    rw [hmid_eq, hmid] at hHok
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hHok
    have hd_ok := List.all_eq_true.mp hHok d (List.mem_range.mpr (by omega))
    rw [beq_iff_eq] at hd_ok
    set off : ℕ := (u + 24).toNat
    have hoff29 : off < 49 := by unfold off; omega
    have hbit := congrArg (fun n => n.testBit off) hd_ok
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        testBit_pow2_sub_one, decide_eq_true hoff29, Bool.and_true, Bool.and_true] at hbit
    set ix : ℕ := 136 + off
    have hix_le : ix ≤ 320 := by unfold ix; omega
    have hidx1 : d * 328 + 136 + off = d * 328 + ix := by unfold ix; omega
    rw [hidx1, (hm32.2 ix d hix_le hd).2] at hbit
    have hh_eq : (ix : ℤ) - ((128 : ℕ) : ℤ) = 32 + u := by unfold ix off; omega
    rw [hh_eq] at hbit
    rw [hbit]
    unfold patchH
    simp only [hu1, hu2, hd, and_self, ↓reduceIte]
    have hpos_eq : (lc != 0) = decide (lc ≠ 0) := by by_cases h : lc = 0 <;> simp [h]
    rw [hpos_eq]
    exact congrArg (Nat.testBit (originStripBits c).2)
      (patch_window_index d u (decide (lc ≠ 0)) hu1)

  · intro h hh1 hh2 d hd1 hd
    refine ageCheck_sound hc age (B:=B0) (H:=H0) ?_ hstep h d hd1 hd
      (by omega) (by omega) (by omega)
    intro x y hb
    unfold B0 at hb
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hb
    exact ⟨hb.1,hb.2.imp (fun u => u.2) (fun u => u.2)⟩

def SigMatches (c : ℕ) (m : ℕ) (sig : ℤ → ℕ) (B H : ℤ × ℕ → Bool) : Prop :=
  (∀ k, sig k ≤ 2) ∧
  (∀ k, sig k ≠ 0 → (k - (m : ℤ)) % 2 = 0) ∧
  (∀ h d, B (h, d) = true ↔ d = 0 ∧ ∃ k : ℤ, h = 32 * k ∧ sig k ≠ 0) ∧
  (∀ k : ℤ, sig k ≠ 0 → ∀ u d, -24 ≤ u → u ≤ 24 → d ≤ 24 →
    H (32 * k + u, d) = patchH c (decide (sig k = 2)) u d)

def nextSig (sig : ℤ → ℕ) (k : ℤ) : ℕ :=
  if sig (k - 1) ≠ 0 ∧ sig (k + 1) = 0 then 2
  else if sig (k - 1) = 0 ∧ sig (k + 1) ≠ 0 then 1
  else 0

def pascalSig : ℕ → ℤ → ℕ
  | 0, k => if k = 0 then 2 else 0
  | 1, k => if k = -1 then 1 else if k = 1 then 2 else 0
  | m + 2, k => nextSig (pascalSig (m + 1)) k

lemma pascalSig_succ (m : ℕ) (k : ℤ) : pascalSig (m + 1) k = nextSig (pascalSig m) k := by
  cases m with
  | zero =>
    unfold pascalSig nextSig
    by_cases h1 : k = -1
    · subst h1; decide
    · by_cases h2 : k = 1
      · subst h2; decide
      · have a1 : k - 1 ≠ 0 := by omega
        have a2 : k + 1 ≠ 0 := by omega
        simp [pascalSig, h1, h2, a1, a2]
  | succ m => rfl

lemma strip_block_step {c : ℕ} (hc : c = 2 ∨ c = 3) {m : ℕ} {sig : ℤ → ℕ} {B H : ℤ × ℕ → Bool}
    (hm : SigMatches c m sig B H) :
    SigMatches c (m + 1) (nextSig sig) (stripEvolve c false B H 32).1 (stripEvolve c false B H 32).2 ∧
    (∀ h d, 1 ≤ d → d ≤ 24 → Covered c B H h d) := by

  obtain ⟨hsig_le, hsig_par, hB, hH⟩ := hm
  -- Erase marks outside radius 24 of active seeds
  set H' : ℤ × ℕ → Bool := fun p =>
    let k := (p.1 + 32) / 64 * 2 + (if (m : ℤ) % 2 = 0 then 0 else 1)
    -- Simpler: use patchH around the nearest 32*k with k ≡ m (mod 2)
    let q := (p.1 + 32 - 32 * ((m : ℤ) % 2)) / 64
    let k0 := 2 * q + (m : ℤ) % 2
    if decide (sig k0 ≠ 0) && decide (-24 ≤ p.1 - 32 * k0) && decide (p.1 - 32 * k0 ≤ 24) then
      patchH c (decide (sig k0 = 2)) (p.1 - 32 * k0) p.2
    else false
  have hH_near : ∀ h d, d ≤ 24 → (∃ u, (∃ k : ℤ, u = 32 * k ∧ sig k ≠ 0) ∧ |h - u| ≤ 24) →
      H (h, d) = H' (h, d) := by
    intro h d hd ⟨u, ⟨k, hu, hk⟩, hdist⟩
    subst hu
    have hdist' := abs_le.mp hdist
    have hpar := hsig_par k hk
    have hk0 : 2 * ((h + 32 - 32 * ((m : ℤ) % 2)) / 64) + (m : ℤ) % 2 = k := by omega
    unfold H'; dsimp only
    rw [hk0]
    have ha : -24 ≤ h - 32 * k := by omega
    have hb : h - 32 * k ≤ 24 := by omega
    simp only [hk, ha, hb, ne_eq, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
    have heq : 32 * k + (h - 32 * k) = h := by ring
    have := hH k hk (h - 32 * k) d ha hb hd
    rwa [heq] at this
  have herase := strip_erase_marks_32 hc false B H H' (fun u => ∃ k : ℤ, u = 32 * k ∧ sig k ≠ 0)
    (fun h d hb => (hB h d).mp hb) hH_near

  have heraseAll := strip_erase_marks hc false B H H' (fun u => ∃ k : ℤ, u = 32 * k ∧ sig k ≠ 0)
    (fun h d hb => (hB h d).mp hb) hH_near

  have hinterval : ∀ k : ℤ, (k - ((m + 1 : ℕ) : ℤ)) % 2 = 0 →
      (∀ h : ℤ, 32 * (k - 1) ≤ h → h ≤ 32 * (k + 1) → ∀ d ≤ 24,
        (stripEvolve c false B H 32).1 (h, d) =
          (decide (nextSig sig k ≠ 0) && decide (d = 0) && decide (h = 32 * k))) ∧
      (nextSig sig k ≠ 0 → ∀ u : ℤ, -24 ≤ u → u ≤ 24 → ∀ d ≤ 24,
        (stripEvolve c false B H 32).2 (32 * k + u, d) = patchH c (decide (nextSig sig k = 2)) u d) ∧
      (∀ h : ℤ, 32*(k-1) ≤ h → h ≤ 32*(k+1) → ∀ d, 1 ≤ d → d ≤ 24 → Covered c B H h d) := by

    intro k hkpar
    set δ : ℤ := 32 * (k - 1)
    set lc := sig (k - 1)
    set rc := sig (k + 1)
    set Bsh : ℤ × ℕ → Bool := fun p => B (p.1 + δ, p.2)
    set Hsh : ℤ × ℕ → Bool := fun p => H' (p.1 + δ, p.2)
    set B2 : ℤ × ℕ → Bool := fun p =>
      decide (p.2 = 0) && ((decide (lc ≠ 0) && decide (p.1 = 0)) || (decide (rc ≠ 0) && decide (p.1 = 64)))
    set H2 : ℤ × ℕ → Bool := fun p =>
      (decide (lc ≠ 0) && patchH c (decide (lc = 2)) p.1 p.2) ||
      (decide (rc ≠ 0) && patchH c (decide (rc = 2)) (p.1 - 64) p.2)
    have hlocAll := strip_block_two_seed_local hc Bsh Hsh B2 H2
      (fun h d hb => by
        unfold B2 at hb; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
        exact ⟨hb.1, hb.2.imp (fun h => h.2) (fun h => h.2)⟩)
      (fun h d hd h1 h2 => by
        unfold Bsh B2
        cases hv : B (h + δ, d) with
        | true =>
          obtain ⟨rfl, k', hk', hsk'⟩ := (hB (h + δ) d).mp hv
          have hk'par := hsig_par k' hsk'
          have hcase : k' = k - 1 ∨ k' = k + 1 := by unfold δ at hk'; push_cast at hkpar; omega
          rcases hcase with rfl | rfl
          · have : h = 0 := by unfold δ at hk'; omega
            simp [this, hsk', lc]
          · have : h = 64 := by unfold δ at hk'; omega
            simp [this, hsk', rc]
        | false =>
          symm; rw [Bool.eq_false_iff]; intro ht
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
          rcases ht with ⟨rfl, ⟨hlc', rfl⟩ | ⟨hrc', rfl⟩⟩
          · have : B (0 + δ, 0) = true := (hB _ _).mpr ⟨rfl, k - 1, by unfold δ; ring, hlc'⟩
            rw [this] at hv; exact Bool.noConfusion hv
          · have : B (64 + δ, 0) = true := (hB _ _).mpr ⟨rfl, k + 1, by unfold δ; ring, hrc'⟩
            rw [this] at hv; exact Bool.noConfusion hv)
      (fun h d hd h1 h2 => by
        unfold Hsh H' H2; dsimp only
        set k0 := 2 * ((h + δ + 32 - 32 * ((m : ℤ) % 2)) / 64) + (m : ℤ) % 2
        have hk0_case : k0 = k - 1 ∨ k0 = k + 1 ∨ (h + δ - 32 * k0 < -24 ∨ 24 < h + δ - 32 * k0) := by
          unfold k0 δ; push_cast at hkpar; omega
        by_cases hwin1 : -24 ≤ h ∧ h ≤ 24
        · have hk0_eq : k0 = k - 1 := by unfold k0 δ; push_cast at hkpar; omega
          rw [hk0_eq]
          have hsub : h + δ - 32 * (k - 1) = h := by unfold δ; ring
          have hfar : patchH c (decide (rc = 2)) (h - 64) d = false := by
            unfold patchH; rw [if_neg (by omega)]
          rw [hsub, hfar, Bool.and_false, Bool.or_false]
          by_cases hlc0 : lc = 0
          · simp [lc, hlc0]
          · simp [lc, hlc0, hwin1.1, hwin1.2]
        · by_cases hwin2 : 40 ≤ h ∧ h ≤ 88
          · have hk0_eq : k0 = k + 1 := by unfold k0 δ; push_cast at hkpar; omega
            rw [hk0_eq]
            have hsub : h + δ - 32 * (k + 1) = h - 64 := by unfold δ; ring
            have hfar : patchH c (decide (lc = 2)) h d = false := by
              unfold patchH; rw [if_neg (by omega)]
            rw [hsub, hfar, Bool.and_false, Bool.false_or]
            by_cases hrc0 : rc = 0
            · simp [rc, hrc0]
            · simp [rc, hrc0, show -24 ≤ h - 64 by omega, show h - 64 ≤ 24 by omega]
          · have hfar1 : patchH c (decide (lc = 2)) h d = false := by
              unfold patchH; rw [if_neg (by omega)]
            have hfar2 : patchH c (decide (rc = 2)) (h - 64) d = false := by
              unfold patchH; rw [if_neg (by omega)]
            rw [hfar1, hfar2, Bool.and_false, Bool.and_false, Bool.or_false]
            have hnotw : ¬ (-24 ≤ h + δ - 32 * k0 ∧ h + δ - 32 * k0 ≤ 24) := by
              rcases hk0_case with heq | heq | hout
              · rw [heq]; unfold δ; omega
              · rw [heq]; unfold δ; omega
              · omega
            split_ifs with hc'
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'; exact (hnotw ⟨hc'.1.2, hc'.2⟩).elim
            · rfl)

    have hloc := hlocAll 32 le_rfl

    have h2s := strip_two_seed_32 hc lc rc (hsig_le (k - 1)) (hsig_le (k + 1))
    have htr := strip_translate c B H' δ 32
    have hmid_eq : xor (decide (lc ≠ 0)) (decide (rc ≠ 0)) = decide (nextSig sig k ≠ 0) := by
      unfold nextSig lc rc
      by_cases h1 : sig (k - 1) = 0 <;> by_cases h2 : sig (k + 1) = 0 <;> simp [h1, h2]

    refine ⟨?_,?_,?_⟩

    · intro h hh1 hh2 d hd
      rw [herase.1 (h, d)]
      have heq : (h - δ) + δ = h := by ring
      have ht := (htr (h - δ) d).1
      rw [heq] at ht
      rw [← ht, (hloc (h - δ) d hd (by unfold δ; omega) (by unfold δ; omega)).1]
      rw [h2s.1 (h - δ) (by unfold δ; omega) (by unfold δ; omega) d hd, hmid_eq]
      congr 1; unfold δ; simp [show (h - 32 * (k - 1) = 32) ↔ (h = 32 * k) by omega]
    · intro hns u hu1 hu2 d hd
      rw [herase.2 (32 * k + u) d hd]
      have heq : (32 + u) + δ = 32 * k + u := by unfold δ; ring
      have ht := (htr (32 + u) d).2
      rw [heq] at ht
      rw [← ht, (hloc (32 + u) d hd (by omega) (by omega)).2 (Or.inl (by rcases hc with rfl | rfl <;> omega))]
      have hmid_true : xor (decide (lc ≠ 0)) (decide (rc ≠ 0)) = true := by
        rw [hmid_eq]; exact decide_eq_true hns
      rw [h2s.2.1 hmid_true u hu1 hu2 d hd]
      have hpos_eq : decide (lc ≠ 0) = decide (nextSig sig k = 2) := by
        unfold nextSig at hns ⊢; unfold lc
        by_cases h1 : sig (k - 1) = 0 <;> by_cases h2 : sig (k + 1) = 0 <;> simp_all
      rw [hpos_eq]

    · intro h hl hr d hd1 hd
      have countEq (s e : ℕ) (hs : s ≤ 31) (he : e ≤ d) :
          stripHitCount c (stripEvolve c false B H s).1 h e =
            stripHitCount c (stripEvolve c false B2 H2 s).1 (h-δ) e := by
        unfold stripHitCount
        congr 1
        apply List.filter_congr
        intro a ha
        by_cases hae : a.2 ≤ e
        · simp only [hae, decide_true, Bool.true_and]
          rw [(heraseAll s).1 (h-a.1,e-a.2)]
          have ht := (strip_translate c B H' δ s (h-δ-a.1) (e-a.2)).1
          rw [show h-δ-a.1+δ=h-a.1 by ring] at ht
          rw [← ht]
          have ma := abs_le.mp (stripMoves_bounds hc ha).1
          exact (hlocAll s (by omega) (h-δ-a.1) (e-a.2) (by omega)
            (by unfold δ; omega) (by unfold δ; omega)).1
        · simp [hae]
      intro h1
      rw [countEq 31 d le_rfl le_rfl] at h1
      obtain ⟨r,hr',hrd,old⟩ := h2s.2.2 (h-δ) (by unfold δ; omega)
        (by unfold δ; omega) d hd1 hd h1
      refine ⟨r,hr',hrd,?_⟩
      rw [countEq (31-r) (d-c*r) (by omega) (by omega)]
      exact old

  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩

  · intro k; unfold nextSig; split_ifs <;> omega
  · intro k hk; unfold nextSig at hk
    by_cases h1 : sig (k - 1) ≠ 0 ∧ sig (k + 1) = 0
    · have := hsig_par (k - 1) h1.1; push_cast; omega
    · by_cases h2 : sig (k - 1) = 0 ∧ sig (k + 1) ≠ 0
      · have := hsig_par (k + 1) h2.2; push_cast; omega
      · simp [h1, h2] at hk
  · intro h d
    by_cases hd14 : d ≤ 24
    · set q : ℤ := (h + 32 - 32 * (((m + 1 : ℕ) : ℤ) % 2)) / 64
      set k : ℤ := 2 * q + (((m + 1 : ℕ) : ℤ) % 2)
      have hkpar : (k - ((m + 1 : ℕ) : ℤ)) % 2 = 0 := by unfold k; omega
      have hhi1 : 32 * (k - 1) ≤ h := by unfold k q; omega
      have hhi2 : h ≤ 32 * (k + 1) := by unfold k q; omega
      rw [(hinterval k hkpar).1 h hhi1 hhi2 d hd14]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hns, hd0⟩, hh⟩; exact ⟨hd0, k, hh, hns⟩
      · rintro ⟨hd0, k', hh, hns'⟩
        have hk'par : (k' - ((m + 1 : ℕ) : ℤ)) % 2 = 0 := by
          unfold nextSig at hns'
          by_cases h1 : sig (k' - 1) ≠ 0 ∧ sig (k' + 1) = 0
          · have := hsig_par (k' - 1) h1.1; push_cast; omega
          · by_cases h2 : sig (k' - 1) = 0 ∧ sig (k' + 1) ≠ 0
            · have := hsig_par (k' + 1) h2.2; push_cast; omega
            · simp [h1, h2] at hns'
        have hk_eq : k' = k := by omega
        rw [← hk_eq]; exact ⟨⟨hns', hd0⟩, hh⟩
    · constructor
      · intro hb
        exfalso
        simp only [stripEvolve, stripStepB, hd14, decide_false, Bool.false_and] at hb
        exact Bool.noConfusion hb
      · rintro ⟨rfl, _⟩; exact (hd14 (Nat.zero_le 24)).elim
  · intro k hk u d hu1 hu2 hd
    have hkpar : (k - ((m + 1 : ℕ) : ℤ)) % 2 = 0 := by
      unfold nextSig at hk
      by_cases h1 : sig (k - 1) ≠ 0 ∧ sig (k + 1) = 0
      · have := hsig_par (k - 1) h1.1; push_cast; omega
      · by_cases h2 : sig (k - 1) = 0 ∧ sig (k + 1) ≠ 0
        · have := hsig_par (k + 1) h2.2; push_cast; omega
        · simp [h1, h2] at hk
    exact (hinterval k hkpar).2.1 hk u hu1 hu2 d hd

  · intro h d hd1 hd

    set q : ℤ := (h + 32 - 32 * (((m + 1 : ℕ) : ℤ) % 2)) / 64
    set k : ℤ := 2 * q + (((m + 1 : ℕ) : ℤ) % 2)
    have hkpar : (k - ((m + 1 : ℕ) : ℤ)) % 2 = 0 := by unfold k; omega
    have hhi1 : 32 * (k - 1) ≤ h := by unfold k q; omega
    have hhi2 : h ≤ 32 * (k + 1) := by unfold k q; omega

    exact (hinterval k hkpar).2.2 h hhi1 hhi2 d hd1 hd

lemma base_strip_sig {c : ℕ} (hc : c = 2 ∨ c = 3) :
    ∀ m ≥ 1, SigMatches c m (pascalSig m)
      (stripEvolve c false stripOrigin stripOrigin (32 * m)).1
      (stripEvolve c false stripOrigin stripOrigin (32 * m)).2 := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      change SigMatches c 1 (pascalSig 1) (stripEvolve c false stripOrigin stripOrigin 32).1
        (stripEvolve c false stripOrigin stripOrigin 32).2
      have hm32 := originStripBits_matches hc 32 le_rfl
      have hbar : checkBarrier c = true := by rcases hc with rfl | rfl; exact barrier2_verified; exact barrier3_verified
      unfold checkBarrier at hbar; simp only [Bool.and_eq_true, beq_iff_eq] at hbar
      have horig := hbar.1.1
      unfold originStripBits at horig
      clear hbar
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k; unfold pascalSig; split_ifs <;> omega
      · intro k hk; unfold pascalSig at hk; split_ifs at hk <;> omega
      · intro h d
        by_cases hwin : -128 ≤ h ∧ h ≤ 192 ∧ d ≤ 24
        · set ix : ℕ := (h + 128).toNat
          have hix_le : ix ≤ 320 := by unfold ix; omega
          have hmB := (hm32.2 ix d hix_le hwin.2.2).1
          have hh_eq : (ix : ℤ) - ((128 : ℕ) : ℤ) = h := by unfold ix; omega
          rw [hh_eq] at hmB
          rw [← hmB, horig, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
              testBit_one_eq_decide, testBit_one_eq_decide]
          have hb64 : (decide (96 ≤ d * 328 + ix) && decide (d * 328 + ix - 96 = 0)) =
              decide (d = 0 ∧ h = -32) := by
            by_cases h1 : d = 0 ∧ h = -32
            · rcases h1 with ⟨rfl, rfl⟩; have : ix = 96 := by unfold ix; omega
              rw [this]; decide
            · have hne : d * 328 + ix ≠ 96 := by unfold ix; omega
              by_cases hle : 96 ≤ d * 328 + ix
              · have : d * 328 + ix - 96 ≠ 0 := by omega
                simp [hle, this, h1]
              · simp [hle, h1]
          have hb96 : (decide (160 ≤ d * 328 + ix) && decide (d * 328 + ix - 160 = 0)) =
              decide (d = 0 ∧ h = 32) := by
            by_cases h1 : d = 0 ∧ h = 32
            · rcases h1 with ⟨rfl, rfl⟩; have : ix = 160 := by unfold ix; omega
              rw [this]; decide
            · have hne : d * 328 + ix ≠ 160 := by unfold ix; omega
              by_cases hle : 160 ≤ d * 328 + ix
              · have : d * 328 + ix - 160 ≠ 0 := by omega
                simp [hle, this, h1]
              · simp [hle, h1]
          rw [hb64, hb96]
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨rfl, -1, by ring, by decide⟩
            · exact ⟨rfl, 1, by ring, by decide⟩
          · rintro ⟨rfl, k, rfl, hk⟩
            unfold pascalSig at hk
            by_cases h1 : k = -1
            · left; exact ⟨rfl, by omega⟩
            · by_cases h2 : k = 1
              · right; exact ⟨rfl, by omega⟩
              · simp [h1, h2] at hk
        · constructor
          · intro hb
            exfalso
            by_cases hd14 : d ≤ 24
            · obtain ⟨u, hu, _, h2'⟩ := strip_B_reach hc false stripOrigin stripOrigin
                (fun x => x = 0) (fun h' d' hb' => by
                  unfold stripOrigin at hb'; rw [decide_eq_true_eq] at hb'
                  rcases Prod.mk.inj hb' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) 32 h d hb
              subst hu; simp only [sub_zero] at h2'; rw [abs_le] at h2'
              rcases hc with rfl | rfl <;> omega
            · simp only [stripEvolve, stripStepB, hd14, decide_false, Bool.false_and] at hb
              exact Bool.noConfusion hb
          · rintro ⟨rfl, k, rfl, hk⟩
            exfalso; unfold pascalSig at hk
            by_cases h1 : k = -1
            · subst h1; omega
            · by_cases h2 : k = 1
              · subst h2; omega
              · simp [h1, h2] at hk
      · intro k hk u d hu1 hu2 hd
        unfold pascalSig at hk
        by_cases h1 : k = -1
        · subst h1
          set ix : ℕ := (u + 96).toNat
          have hix_le : ix ≤ 320 := by unfold ix; omega
          have hmH := (hm32.2 ix d hix_le hd).2
          have hh_eq : (ix : ℤ) - ((128 : ℕ) : ℤ) = 32 * (-1) + u := by unfold ix; omega
          rw [hh_eq] at hmH; rw [← hmH]
          unfold patchH; simp only [hu1, hu2, hd, and_self, ↓reduceIte]
          have hneg : decide (pascalSig 1 (-1) = 2) = false := by decide
          rw [hneg]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
        · by_cases h2 : k = 1
          · subst h2
            set ix : ℕ := (u + 160).toNat
            have hix_le : ix ≤ 320 := by unfold ix; omega
            have hmH := (hm32.2 ix d hix_le hd).2
            have hh_eq : (ix : ℤ) - ((128 : ℕ) : ℤ) = 32 * 1 + u := by unfold ix; omega
            rw [hh_eq] at hmH; rw [← hmH]
            unfold patchH; simp only [hu1, hu2, hd, and_self, ↓reduceIte]
            have hpos : decide (pascalSig 1 1 = 2) = true := by decide
            rw [hpos]; simp only [↓reduceIte]; rfl
          · simp [h1, h2] at hk
    · have heq : 32 * (m + 1) = 32 * m + 32 := by ring
      have hps : pascalSig (m + 1) = nextSig (pascalSig m) := funext (pascalSig_succ m)
      rw [heq, stripEvolve_add, hps]
      exact (strip_block_step hc (ih (by omega))).1

lemma first_age {c : ℕ} (hc : c = 2 ∨ c = 3)
    (h : ℤ) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 24) :
    Covered c stripOrigin stripOrigin h d := by
  have hcheck : ageCheck c (1 <<< 128,1 <<< 128) 32 193 = true := by
    have hb : checkBarrier c = true := by
      rcases hc with rfl | rfl
      · exact barrier2_verified
      · exact barrier3_verified
    unfold checkBarrier at hb
    simp only [Bool.and_eq_true] at hb
    exact hb.2
  have hsupp : ∀ h d, stripOrigin (h,d) = true → d = 0 ∧ (h = 0 ∨ h = 64) := by
    intro x y hv
    unfold stripOrigin at hv
    rw [decide_eq_true_eq] at hv
    rcases Prod.mk.inj hv with ⟨rfl,rfl⟩
    exact ⟨rfl,Or.inl rfl⟩
  intro hone
  have hp : 0 < ((stripMoves c).filter (fun a => decide (a.2 ≤ d) &&
      (stripEvolve c false stripOrigin stripOrigin 31).1 (h-a.1,d-a.2))).length :=
    by unfold stripHitCount at hone; omega
  obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos hp
  rw [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨u,hu,_,hu'⟩ := strip_B_reach hc false stripOrigin stripOrigin
    (fun x => x = 0) (fun i j hij => by
      unfold stripOrigin at hij; rw [decide_eq_true_eq] at hij
      rcases Prod.mk.inj hij with ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩) 31 _ _ ha.2.2
  have ma := abs_le.mp (stripMoves_bounds hc ha.1).2.1
  rw [abs_le] at hu'
  have hh : -96 ≤ h ∧ h ≤ 96 := by rcases hc with rfl|rfl <;> omega
  exact ageCheck_sound hc hcheck hsupp (originStripBits_matches hc)
    h d hd1 hd (by omega) (by omega) (by omega) hone

lemma global_age {c : ℕ} (hc : c = 2 ∨ c = 3)
    (m : ℕ) (h : ℤ) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 24) :
    stripHitCount c (baseStripB c (32*m + 31)) h d = 1 →
    ∃ r : ℕ, (r = 2 ∨ r = 4 ∨ r = 8) ∧ c*r ≤ d ∧
      0 < stripHitCount c (baseStripB c (32*m + (31-r))) h (d-c*r) := by
  let z := stripEvolve c false stripOrigin stripOrigin (32*m)
  have hcvr : Covered c z.1 z.2 h d := by
    by_cases hm : m = 0
    · subst m
      exact first_age hc h d hd1 hd
    · exact (strip_block_step hc (base_strip_sig hc m (by omega))).2 h d hd1 hd
  have eq (s : ℕ) :
      baseStripB c (32*m + s) = (stripEvolve c false z.1 z.2 s).1 := by
    have ht := funext (fun p => (strip_base_bridge hc (32*m+s) p).1)
    rw [stripEvolve_add] at ht
    exact ht.symm
  intro hone
  rw [eq] at hone
  obtain ⟨r,hr,hle,hpos⟩ := hcvr hone
  refine ⟨r,hr,hle,?_⟩
  rw [eq]
  exact hpos

lemma reflect_hits (t : ℕ) (x y : ℤ) :
    hitCount (baseBH t).1 (-x,y) = hitCount (baseBH t).1 (x,y) := by
  let f : Cell → Cell := fun p => (-p.1,p.2)
  have hp : (knightList.map f).Perm knightList := by unfold f; decide
  unfold hitCount
  rw [← (hp.filter (fun d => (baseBH t).1 ((-x,y) + d))).length_eq,
    List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  rintro ⟨u,v⟩ _
  change (baseBH t).1 (-x + -u,y+v) = (baseBH t).1 (x+u,y+v)
  rw [show -x + -u = -(x+u) by ring]
  exact (baseBH_nx t (x+u) (y+v)).1

def Face (c : ℕ) (x y : ℤ) : ℤ := if c = 2 then x else x+y
def Along (c : ℕ) (x y : ℤ) : ℤ := if c = 2 then y else y-x

lemma board_hits {c : ℕ} (hc : c = 2 ∨ c = 3)
    (t d : ℕ) (hd14 : d ≤ 24) (x y : ℤ)
    (dep : (d:ℤ) = (c:ℤ) * ((t+1:ℕ):ℤ) - Face c x y) :
    stripHitCount c (baseStripB c t) (Along c x y) d =
      hitCount (baseBH t).1 (x,y) := by
  rcases hc with rfl | rfl
  · let h := y
    change (d:ℤ) = 2 * ((t+1:ℕ):ℤ) - x at dep
    set cell : Cell := (2 * ((t + 1 : ℕ) : ℤ) - (d : ℤ), h)
    have hnbr : ∀ (k : Cell) (dh : ℤ) (dd : ℕ),
        dh = -k.2 → (dd : ℤ) = 2 + k.1 →
        (baseBH t).1 (cell + k) = (decide (dd ≤ d) && baseStripB 2 t (h - dh, d - dd)) := by
      intro k dh dd hdh hdd
      unfold baseStripB
      simp only [↓reduceIte]
      by_cases hle : dd ≤ d
      · have hd14' : d - dd ≤ 24 := by omega
        simp only [hle, hd14', decide_true, Bool.true_and]
        apply congrArg (baseBH t).1; unfold cell; apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> omega
      · simp only [hle, decide_false, Bool.false_and]
        cases hv : (baseBH t).1 (cell + k) with
        | false => rfl
        | true =>
          exfalso
          have hbd := abs_le.mp (baseB_inD t _ hv).1
          unfold cell at hbd; simp only [Prod.fst_add] at hbd; push_cast at hbd; omega
    set f : Cell → Bool := fun k => (baseBH t).1 (cell + k)
    set g : ℤ × ℕ → Bool := fun m => decide (m.2 ≤ d) && baseStripB 2 t (h - m.1, d - m.2)
    have hcnt : stripHitCount 2 (baseStripB 2 t) h d = hitCount (baseBH t).1 cell := by
      unfold stripHitCount hitCount
      rw [← (knightListC2_perm.filter f).length_eq]
      unfold stripMoves knightListC2; simp only [↓reduceIte]
      symm
      exact filter_cons_length_eq f g (hnbr (-2, -1) 1 0 rfl rfl) <|
        filter_cons_length_eq f g (hnbr (-2, 1) (-1) 0 rfl rfl) <|
        filter_cons_length_eq f g (hnbr (-1, -2) 2 1 rfl rfl) <|
        filter_cons_length_eq f g (hnbr (-1, 2) (-2) 1 rfl rfl) <|
        filter_cons_length_eq f g (hnbr (1, -2) 2 3 rfl rfl) <|
        filter_cons_length_eq f g (hnbr (1, 2) (-2) 3 rfl rfl) <|
        filter_cons_length_eq f g (hnbr (2, -1) 1 4 rfl rfl) <|
        filter_cons_length_eq f g (hnbr (2, 1) (-1) 4 rfl rfl) rfl
    have eq : cell = (x,y) := by unfold cell h; apply Prod.ext <;> dsimp only; all_goals omega
    rw [eq] at hcnt
    exact hcnt
  · let h := y-x
    change (d:ℤ) = 3 * ((t+1:ℕ):ℤ) - (x+y) at dep
    have hpar : (h + (d : ℤ) - 3 * ((t + 1 : ℕ) : ℤ)) % 2 = 0 := by unfold h; omega
    set cell : Cell :=
      ((h + (d : ℤ) - 3 * ((t + 1 : ℕ) : ℤ)) / 2, (h - (d : ℤ) + 3 * ((t + 1 : ℕ) : ℤ)) / 2)
    have hnbr : ∀ (k : Cell) (dh : ℤ) (dd : ℕ),
        dh = -(k.1 + k.2) → (dd : ℤ) = 3 - k.1 + k.2 →
        (baseBH t).1 (cell + k) = (decide (dd ≤ d) && baseStripB 3 t (h - dh, d - dd)) := by
      intro k dh dd hdh hdd
      unfold baseStripB; simp only [show ¬(3 = 2) by decide, ↓reduceIte]
      by_cases hle : dd ≤ d
      · have hd14' : d - dd ≤ 24 := by omega
        have hpar' : (h - dh + ((d - dd : ℕ) : ℤ) - 3 * (t : ℤ)) % 2 = 0 := by
          push_cast at hpar; omega
        simp only [hle, hd14', hpar', decide_true, Bool.true_and]
        apply congrArg (baseBH t).1; unfold cell
        apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast at hpar ⊢ <;> omega
      · simp only [hle, decide_false, Bool.false_and]
        cases hv : (baseBH t).1 (cell + k) with
        | false => rfl
        | true =>
          exfalso
          have hbd := (baseB_inD t _ hv).2.2
          have h1 := neg_le_abs (cell + k).1
          have h2 := le_abs_self (cell + k).2
          unfold cell at hbd h1 h2; simp only [Prod.fst_add, Prod.snd_add] at hbd h1 h2
          push_cast at hpar; omega
    set f : Cell → Bool := fun k => (baseBH t).1 (cell + k)
    set g : ℤ × ℕ → Bool := fun m => decide (m.2 ≤ d) && baseStripB 3 t (h - m.1, d - m.2)
    have hcnt : stripHitCount 3 (baseStripB 3 t) h d = hitCount (baseBH t).1 cell := by
      unfold stripHitCount hitCount
      rw [← (knightListC3_perm.filter f).length_eq]
      unfold stripMoves knightListC3; simp only [show ¬(3 = 2) by decide, ↓reduceIte]
      symm
      exact filter_cons_length_eq f g (hnbr (1, -2) 1 0 rfl rfl) <|
        filter_cons_length_eq f g (hnbr (2, -1) (-1) 0 rfl rfl) <|
        filter_cons_length_eq f g (hnbr (-1, -2) 3 2 rfl rfl) <|
        filter_cons_length_eq f g (hnbr (2, 1) (-3) 2 rfl rfl) <|
        filter_cons_length_eq f g (hnbr (-2, -1) 3 4 rfl rfl) <|
        filter_cons_length_eq f g (hnbr (1, 2) (-3) 4 rfl rfl) <|
        filter_cons_length_eq f g (hnbr (-2, 1) 1 6 rfl rfl) <|
        filter_cons_length_eq f g (hnbr (-1, 2) (-1) 6 rfl rfl) rfl
    have eq : cell = (-x,y) := by unfold cell h; apply Prod.ext <;> dsimp only; all_goals omega
    rw [eq,reflect_hits] at hcnt
    exact hcnt

open OMA.S_oeis_a322049_c2

lemma card_hits {t : ℕ} (ht : 0 < t) (x y : ℤ) :
    hitCount (baseBH t).1 (x,y) =
      ((nbrs (x,y)).filter fun p => p ∈ gen t \ gen (t-1)).card := by
  rw [hitCount_eq_card]
  congr 1
  ext q
  simp only [Finset.mem_filter,baseB_iff_new ht]

lemma older_parent {c t : ℕ} (hc : c = 2 ∨ c = 3)
    (m : ℕ) (ht : t = 32*m+32) (x y : ℤ)
    (hlo : 1 ≤ (c:ℤ)*(t:ℤ)-Face c x y)
    (hhi : (c:ℤ)*(t:ℤ)-Face c x y ≤ 24)
    (one : ((nbrs (x, y)).filter fun p => p ∈ gen (t-1) \ gen (t-2)).card = 1) :
    ∃ a : ℕ, (a = 3 ∨ a = 5 ∨ a = 9) ∧
      ∃ p ∈ nbrs (x, y), p ∈ gen (t-a) \ gen (t-a-1) := by
  let d := ((c:ℤ)*(t:ℤ)-Face c x y).toNat
  have hd1 : 1 ≤ d := by unfold d; omega
  have hd : d ≤ 24 := by unfold d; omega
  have hdZ : (d:ℤ) = (c:ℤ)*(t:ℤ)-Face c x y := by unfold d; omega
  have first : stripHitCount c (baseStripB c (32*m+31)) (Along c x y) d = 1 := by
    have hb := board_hits hc (32*m+31) d hd x y (by
      rw [show 32*m+31+1 = t by omega]; exact hdZ)
    rw [hb,card_hits (by omega),show 32*m+31=t-1 by omega,
      show t-1-1=t-2 by omega]
    exact one
  obtain ⟨r,hr,hcr,hpos⟩ := global_age hc m (Along c x y) d hd1 hd first
  have eq : (↑(d-c*r : ℕ):ℤ) = (c:ℤ) * ((32*m+(31-r)+1:ℕ):ℤ) - Face c x y := by
    rcases hc with rfl|rfl <;> push_cast at * <;> omega
  rw [board_hits hc _ _ (by omega) x y eq,card_hits (by omega)] at hpos
  refine ⟨r+1,by omega,?_⟩
  rw [show 32*m+(31-r)=t-(r+1) by omega] at hpos
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hpos
  exact ⟨p,Finset.mem_filter.mp hp⟩

end BentExterior

open BentExterior

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_oeis_a322049_c2_R1_H1_R1.H4 := by
  intro k hk t x y _ _ hax hdg hnear one
  let m := (2:ℕ)^(k-5)-1
  have ht : t = 32*m+32 := by
    have hs : k = 5 + (k-5) := by omega
    have hp : t = 32 * (2:ℕ)^(k-5) := by
      unfold t
      conv_lhs => rw [hs,pow_add]
      rfl
    have hpos : 0 < (2:ℕ)^(k-5) := by positivity
    unfold m
    omega
  rcases hnear with ax | dg
  · refine older_parent (c:=2) (Or.inl rfl) m ht x y ?_ ?_ one <;> simp [Face] <;> omega
  · refine older_parent (c:=3) (Or.inr rfl) m ht x y ?_ ?_ one <;> simp [Face] <;> omega

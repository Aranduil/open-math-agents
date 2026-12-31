import OMAReductions.R_oeis_a322049_c2_R1

-- Proof of oeis-a322049-c2.R1.H2 (bent-sector copying law for the knight-move Ulam-Warburton automaton).
-- Formalized in Lean 4.33.1 / Mathlib using pure-Nat kernel-verified finite certificates (`decide +kernel`)
-- combined with strip-automaton block propagation, Pascal-mod-2 signatures, exterior cut barriers,
-- single-seed transfer, and bent-sector edge induction.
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

lemma baseB_parity (t : ℕ) (p : Cell) (hp : (baseBH t).1 p = true) :
    (p.1 + p.2) % 2 = (t : ℤ) % 2 := by
  induction t generalizing p with
  | zero =>
    simp [baseBH, evolve, originB] at hp
    subst hp; decide
  | succ t ih =>
    simp only [baseBH, evolve, stepB, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hlen : (knightList.filter (fun d => (baseBH t).1 (p + d))).length = 1 := hp.2
    have hpos : 0 < (knightList.filter (fun d => (baseBH t).1 (p + d))).length := by omega
    obtain ⟨d, hd⟩ := List.exists_mem_of_length_pos hpos
    rw [List.mem_filter] at hd
    have hq := ih (p + d) hd.2
    have hdp : (d.1 + d.2) % 2 = 1 := by
      have hm := hd.1
      simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [Prod.fst_add, Prod.snd_add] at hq
    push_cast
    omega

lemma baseH_no_subdiag {T : ℕ} (hTeven : T % 2 = 0) (p : Cell)
    (hsum : p.1 + p.2 = 3 * (T : ℤ) - 1) : (baseBH T).2 p = false := by
  cases h : (baseBH T).2 p with
  | false => rfl
  | true =>
    exfalso
    have hrec : ∀ t : ℕ, (baseBH t).2 p = true →
        (∃ u ≤ t, (baseBH u).1 p = true) ∨
        (∃ u < t, ∃ d ∈ knightList, (baseBH u).1 (p + d) = true) := by
      intro t ht
      induction t with
      | zero => exact Or.inl ⟨0, le_rfl, ht⟩
      | succ t ih =>
        simp only [baseBH, evolve, stepH, Bool.or_eq_true, List.any_eq_true] at ht
        rcases ht with hold | ⟨d, hd, hpd⟩
        · rcases ih hold with ⟨u, hu, hb⟩ | ⟨u, hu, d, hd, hb⟩
          · exact Or.inl ⟨u, by omega, hb⟩
          · exact Or.inr ⟨u, by omega, d, hd, hb⟩
        · exact Or.inr ⟨t, Nat.lt_succ_self t, d, hd, hpd⟩
    rcases hrec T h with ⟨u, hu, hb⟩ | ⟨u, hu, d, hd, hb⟩
    · have hpar := baseB_parity u p hb
      have hbd := (baseB_inD u p hb).2.2
      have habs : p.1 + p.2 ≤ |p.1| + |p.2| := add_le_add (le_abs_self _) (le_abs_self _)
      have huT : u = T := by omega
      subst huT
      omega
    · have hpar := baseB_parity u (p + d) hb
      have hbd := (baseB_inD u (p + d) hb).2.2
      simp only [Prod.fst_add, Prod.snd_add] at hpar hbd
      have hdp : (d.1 + d.2) % 2 = 1 := by
        simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hdd : d.1 + d.2 ≥ -3 := by
        have := knight_delta hd
        have := neg_abs_le d.1; have := neg_abs_le d.2; omega
      have habs : p.1 + d.1 + (p.2 + d.2) ≤ |p.1 + d.1| + |p.2 + d.2| :=
        add_le_add (le_abs_self _) (le_abs_self _)
      omega

lemma evolve_translate (B0 H0 : Cell → Bool) (v : Cell) (t : ℕ) (p : Cell) :
    (evolve (fun x => B0 (x + v)) (fun x => H0 (x + v)) t).1 p = (evolve B0 H0 t).1 (p + v) ∧
    (evolve (fun x => B0 (x + v)) (fun x => H0 (x + v)) t).2 p = (evolve B0 H0 t).2 (p + v) := by
  induction t generalizing p with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    have ihB : (evolve (fun y => B0 (y + v)) (fun y => H0 (y + v)) t).1 =
        (fun x => (evolve B0 H0 t).1 (x + v)) := funext (fun x => (ih x).1)
    have ihH : (evolve (fun y => B0 (y + v)) (fun y => H0 (y + v)) t).2 =
        (fun x => (evolve B0 H0 t).2 (x + v)) := funext (fun x => (ih x).2)
    have hhc : hitCount (fun x => (evolve B0 H0 t).1 (x + v)) p =
        hitCount (evolve B0 H0 t).1 (p + v) := by
      unfold hitCount
      congr 1
      apply List.filter_congr
      intro d _
      dsimp only
      have hadd : p + d + v = p + v + d := by abel
      rw [hadd]
    constructor
    · simp only [evolve, stepB]
      rw [ihB, ihH, hhc]
    · simp only [evolve, stepH]
      rw [ihB, ihH]
      dsimp only
      congr 1
      apply congrArg (List.any knightList)
      funext d
      have hadd : p + d + v = p + v + d := by abel
      rw [hadd]

lemma baseB_diag_front (t : ℕ) :
    ∀ x y : ℤ, x + y = 3 * (t : ℤ) →
      (baseBH t).1 (x, y) =
        if h : ∃ r : ℕ, r ≤ t ∧ x = 2 * (t : ℤ) - (r : ℤ)
        then decide (t.choose (Classical.choose h) % 2 = 1)
        else false := by
  induction t with
  | zero =>
    intro x y hxy
    simp only [Nat.cast_zero, mul_zero, zero_sub] at hxy ⊢
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := by omega
      subst hy
      have hex : ∃ r : ℕ, r ≤ 0 ∧ (0 : ℤ) = -(r : ℤ) := ⟨0, le_rfl, by omega⟩
      rw [dif_pos hex]
      have hr : Classical.choose hex = 0 := by have := (Classical.choose_spec hex).1; omega
      rw [hr]
      decide
    · have hnex : ¬ ∃ r : ℕ, r ≤ 0 ∧ x = -(r : ℤ) := by rintro ⟨r, hr, hx'⟩; omega
      rw [dif_neg hnex]
      simp [baseBH, evolve, originB, hx]
  | succ t ih =>
    intro x y hxy
    have hH0 : (baseBH t).2 (x, y) = false := by
      cases hv : (baseBH t).2 (x, y) with
      | false => rfl
      | true =>
        exfalso
        have hbd := (baseH_inD t (x, y) hv).2.2
        dsimp only at hbd
        have habs : x + y ≤ |x| + |y| := add_le_add (le_abs_self _) (le_abs_self _)
        push_cast at hxy
        omega
    have hout : ∀ d ∈ knightList, d ≠ (-2, -1) → d ≠ (-1, -2) →
        (baseBH t).1 ((x, y) + d) = false := by
      intro d hd h1 h2
      cases hv : (baseBH t).1 ((x, y) + d) with
      | false => rfl
      | true =>
        exfalso
        have hbd := (baseB_inD t ((x, y) + d) hv).2.2
        simp only [Prod.fst_add, Prod.snd_add] at hbd
        have habs : (x + d.1) + (y + d.2) ≤ |x + d.1| + |y + d.2| :=
          add_le_add (le_abs_self _) (le_abs_self _)
        simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals (try exact (h1 rfl).elim)
        all_goals (try exact (h2 rfl).elim)
        all_goals (push_cast at hxy; omega)
    have hstep : (baseBH (t + 1)).1 (x, y) =
        ((baseBH t).1 (x - 2, y - 1) ^^ (baseBH t).1 (x - 1, y - 2)) := by
      change stepB (baseBH t).1 (baseBH t).2 (x, y) = _
      unfold stepB
      rw [hH0]
      simp only [Bool.not_false, Bool.true_and]
      unfold hitCount knightList
      have hf1 := hout (2, 1) (by decide) (by decide) (by decide)
      have hf2 := hout (1, 2) (by decide) (by decide) (by decide)
      have hf3 := hout (-1, 2) (by decide) (by decide) (by decide)
      have hf4 := hout (-2, 1) (by decide) (by decide) (by decide)
      have hf5 := hout (1, -2) (by decide) (by decide) (by decide)
      have hf6 := hout (2, -1) (by decide) (by decide) (by decide)
      have heq1 : (x, y) + (-2, -1) = (x - 2, y - 1) := by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
      have heq2 : (x, y) + (-1, -2) = (x - 1, y - 2) := by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
      simp only [List.filter_cons, List.filter_nil, hf1, hf2, hf3, hf4, hf5, hf6, heq1, heq2]
      cases (baseBH t).1 (x - 2, y - 1) <;> cases (baseBH t).1 (x - 1, y - 2) <;> decide
    rw [hstep, ih (x - 2) (y - 1) (by push_cast at hxy; omega),
      ih (x - 1) (y - 2) (by push_cast at hxy; omega)]
    by_cases hex : ∃ r : ℕ, r ≤ t + 1 ∧ x = 2 * ((t + 1 : ℕ) : ℤ) - (r : ℤ)
    · rw [dif_pos hex]
      set r := Classical.choose hex
      have hr : r ≤ t + 1 ∧ x = 2 * ((t + 1 : ℕ) : ℤ) - (r : ℤ) := Classical.choose_spec hex
      rcases eq_or_ne r 0 with hr0 | hrpos
      · have hex1 : ∃ r1 : ℕ, r1 ≤ t ∧ x - 2 = 2 * (t : ℤ) - (r1 : ℤ) :=
          ⟨0, Nat.zero_le t, by push_cast at hr; omega⟩
        have hnex2 : ¬ ∃ r2 : ℕ, r2 ≤ t ∧ x - 1 = 2 * (t : ℤ) - (r2 : ℤ) := by
          rintro ⟨r2, _, h⟩; push_cast at hr; omega
        rw [dif_pos hex1, dif_neg hnex2]
        have hr1 : Classical.choose hex1 = 0 := by
          have := (Classical.choose_spec hex1).2; push_cast at hr; omega
        rw [hr0, hr1, Nat.choose_zero_right, Nat.choose_zero_right]; decide
      · obtain ⟨k, hrk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
        by_cases hkt : k = t
        · subst k
          have hnex1 : ¬ ∃ r1 : ℕ, r1 ≤ t ∧ x - 2 = 2 * (t : ℤ) - (r1 : ℤ) := by
            rintro ⟨r1, h1, h2⟩; push_cast at hr; omega
          have hex2 : ∃ r2 : ℕ, r2 ≤ t ∧ x - 1 = 2 * (t : ℤ) - (r2 : ℤ) :=
            ⟨t, le_rfl, by push_cast at hr; omega⟩
          rw [dif_neg hnex1, dif_pos hex2]
          have hr2 : Classical.choose hex2 = t := by
            have := (Classical.choose_spec hex2).2; push_cast at hr; omega
          rw [hrk, hr2, Nat.choose_self, Nat.choose_self]; decide
        · have hex1 : ∃ r1 : ℕ, r1 ≤ t ∧ x - 2 = 2 * (t : ℤ) - (r1 : ℤ) :=
            ⟨k + 1, by omega, by push_cast at hr ⊢; omega⟩
          have hex2 : ∃ r2 : ℕ, r2 ≤ t ∧ x - 1 = 2 * (t : ℤ) - (r2 : ℤ) :=
            ⟨k, by omega, by push_cast at hr ⊢; omega⟩
          rw [dif_pos hex1, dif_pos hex2]
          have hr1 : Classical.choose hex1 = k + 1 := by
            have := (Classical.choose_spec hex1).2; push_cast at hr; omega
          have hr2 : Classical.choose hex2 = k := by
            have := (Classical.choose_spec hex2).2; push_cast at hr; omega
          rw [hrk, hr1, hr2, Nat.choose_succ_succ, Nat.add_mod]
          rcases Nat.mod_two_eq_zero_or_one (t.choose k) with ha | ha <;>
            rcases Nat.mod_two_eq_zero_or_one (t.choose (k + 1)) with hb | hb <;>
            simp [ha, hb]
    · rw [dif_neg hex]
      have hnex1 : ¬ ∃ r1 : ℕ, r1 ≤ t ∧ x - 2 = 2 * (t : ℤ) - (r1 : ℤ) := by
        rintro ⟨r1, h1, h2⟩
        exact hex ⟨r1, by omega, by push_cast; omega⟩
      have hnex2 : ¬ ∃ r2 : ℕ, r2 ≤ t ∧ x - 1 = 2 * (t : ℤ) - (r2 : ℤ) := by
        rintro ⟨r2, h1, h2⟩
        exact hex ⟨r2 + 1, by omega, by push_cast; omega⟩
      rw [dif_neg hnex1, dif_neg hnex2]; rfl

lemma choose_two_pow_sub_one_odd (k r : ℕ) (hr : r ≤ 2 ^ k - 1) :
    ((2 ^ k - 1).choose r) % 2 = 1 := by
  induction k generalizing r with
  | zero =>
    have : r = 0 := by omega
    subst this; decide
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have hmod : (2 ^ (k + 1) - 1) % 2 = 1 := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := 2 ^ (k + 1) - 1) (k := r)
    change ((2 ^ (k + 1) - 1).choose r) % 2 = _ % 2 at hluc
    rw [hluc, hdiv, hmod]
    have h1 : (1 : ℕ).choose (r % 2) = 1 := by
      rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h]
    have h2 : ((2 ^ k - 1).choose (r / 2)) % 2 = 1 := ih (r / 2) (by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega)
    rw [h1, one_mul, h2]

lemma baseB_exposed_diag {k : ℕ} (_hk : 1 ≤ k) (r : ℕ) (hr : r ≤ 2 ^ k - 1) :
    (baseBH (2 ^ k - 1)).1 (2 * ((2 ^ k - 1 : ℕ) : ℤ) - (r : ℤ), ((2 ^ k - 1 : ℕ) : ℤ) + (r : ℤ)) = true := by
  rw [baseB_diag_front (2 ^ k - 1) _ _ (by omega)]
  have hex : ∃ r' : ℕ, r' ≤ 2 ^ k - 1 ∧
      2 * ((2 ^ k - 1 : ℕ) : ℤ) - (r : ℤ) = 2 * ((2 ^ k - 1 : ℕ) : ℤ) - (r' : ℤ) :=
    ⟨r, hr, rfl⟩
  rw [dif_pos hex]
  have hr' : Classical.choose hex = r := by
    have := (Classical.choose_spec hex).2; omega
  rw [hr', choose_two_pow_sub_one_odd k r hr]
  rfl

end BentCore

namespace BentCorner

open BentCore

def mkMask (A B pitch : ℕ) : ℕ :=
  (List.range (A + 1)).foldl
    (fun acc a => acc ||| (((1 <<< (B + 1)) - 1) <<< (a * pitch))) 0

def stepCorner (mask own : ℕ) (moves : List ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let (b, h) := st
  let (one, many) := moves.foldl (fun (acc : ℕ × ℕ) k =>
    let c := (b <<< k) &&& mask
    (acc.1 ||| c, acc.2 ||| (acc.1 &&& c))) (0, 0)
  let prev := (h <<< own) &&& mask
  (one ^^^ (one &&& (prev ||| many)), prev ||| one)

def iterCorner (mask own : ℕ) (moves : List ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, st => st
  | n + 1, st => iterCorner mask own moves n (stepCorner mask own moves st)

lemma iterCorner_add (mask own : ℕ) (moves : List ℕ) (m n : ℕ) (st : ℕ × ℕ) :
    iterCorner mask own moves (m + n) st =
      iterCorner mask own moves n (iterCorner mask own moves m st) := by
  induction m generalizing st with
  | zero => simp [iterCorner]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (stepCorner mask own moves st)

lemma iterCorner_periodic {mask own : ℕ} {moves : List ℕ} {st : ℕ × ℕ} {r per : ℕ}
    (_hper : 0 < per)
    (hcyc : iterCorner mask own moves (r + per) st = iterCorner mask own moves r st) :
    ∀ t ≥ r, iterCorner mask own moves t st =
      iterCorner mask own moves (r + (t - r) % per) st := by
  intro t ht
  have hq : ∀ q n : ℕ, iterCorner mask own moves (r + q * per + n) st =
      iterCorner mask own moves (r + n) st := by
    intro q
    induction q with
    | zero => intro n; simp
    | succ q ih =>
      intro n
      have h1 : r + (q + 1) * per + n = r + per + (q * per + n) := by ring
      rw [h1, iterCorner_add, hcyc, ← iterCorner_add, ← Nat.add_assoc, ih n]
  have hdiv : t = r + ((t - r) / per) * per + (t - r) % per := by
    have hdm := Nat.div_add_mod (t - r) per
    rw [Nat.mul_comm] at hdm
    omega
  conv_lhs => rw [hdiv]
  exact hq ((t - r) / per) ((t - r) % per)

lemma testBit_pow2_sub_one (n i : ℕ) : (((1 <<< n) - 1 : ℕ)).testBit i = decide (i < n) := by
  have h1 : (1 <<< n : ℕ) = 2 ^ n := by simp [Nat.shiftLeft_eq]
  rw [h1]
  exact Nat.testBit_two_pow_sub_one n i

lemma foldl_mkMask_testBit (B pitch : ℕ) (l : List ℕ) (init idx : ℕ) :
    (l.foldl (fun acc a => acc ||| (((1 <<< (B + 1)) - 1) <<< (a * pitch))) init).testBit idx =
      (init.testBit idx || l.any (fun a => decide (a * pitch ≤ idx ∧ idx - a * pitch ≤ B))) := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_pow2_sub_one]
    have hge : (decide (a * pitch ≤ idx) && decide (idx - a * pitch < B + 1)) =
        decide (a * pitch ≤ idx ∧ idx - a * pitch ≤ B) := by
      by_cases h1 : a * pitch ≤ idx
      · by_cases h2 : idx - a * pitch ≤ B
        · simp [h1, h2, show idx - a * pitch < B + 1 by omega]
        · simp [h1, h2, show ¬ idx - a * pitch < B + 1 by omega]
      · simp [h1]
    rw [hge]
    cases init.testBit idx <;> cases decide (a * pitch ≤ idx ∧ idx - a * pitch ≤ B) <;> simp

lemma mkMask_testBit {A B pitch a b : ℕ} (hBp : B < pitch) (hb : b < pitch) :
    (mkMask A B pitch).testBit (a * pitch + b) = decide (a ≤ A ∧ b ≤ B) := by
  unfold mkMask
  rw [foldl_mkMask_testBit]
  simp only [Nat.zero_testBit, Bool.false_or]
  by_cases hcond : a ≤ A ∧ b ≤ B
  · rw [decide_eq_true hcond, List.any_eq_true]
    refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
    rw [decide_eq_true_iff]
    exact ⟨Nat.le_add_right _ _, by omega⟩
  · rw [decide_eq_false hcond]
    rw [Bool.eq_false_iff]
    intro hany
    rw [List.any_eq_true] at hany
    rcases hany with ⟨a', ha', hle⟩
    rw [List.mem_range] at ha'
    rw [decide_eq_true_iff] at hle
    have ha_eq : a' = a := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (a' + 1) * pitch ≤ a * pitch := Nat.mul_le_mul_right pitch hlt
        have h2 : (a' + 1) * pitch = a' * pitch + pitch := by ring
        omega
      · have h1 : (a + 1) * pitch ≤ a' * pitch := Nat.mul_le_mul_right pitch hgt
        have h2 : (a + 1) * pitch = a * pitch + pitch := by ring
        omega
    subst a'
    have : a * pitch + b - a * pitch = b := by omega
    rw [this] at hle
    exact hcond ⟨by omega, hle.2⟩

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
      simp only [hbx, ↓reduceIte, Bool.false_eq_true, List.length_cons] <;>
      (generalize (rest.filter (fun y => (g y).testBit idx)).length = cnt
       cases o.testBit idx <;> cases m.testBit idx <;>
         (cases cnt with
          | zero => simp
          | succ n => cases n <;> simp))

lemma foldl_count_testBit (b mask idx : ℕ) (ms : List ℕ) (o m : ℕ) :
    let res := ms.foldl (fun (acc : ℕ × ℕ) k =>
      let c := (b <<< k) &&& mask
      (acc.1 ||| c, acc.2 ||| (acc.1 &&& c))) (o, m)
    let cnt := (ms.filter (fun k => ((b <<< k) &&& mask).testBit idx)).length
    res.1.testBit idx = (o.testBit idx || decide (1 ≤ cnt)) ∧
    res.2.testBit idx = (m.testBit idx || (o.testBit idx && decide (1 ≤ cnt)) || decide (2 ≤ cnt)) :=
  foldl_bit_count (fun k => (b <<< k) &&& mask) idx ms o m

lemma foldl_count_clean (b mask idx : ℕ) (hmask : mask.testBit idx = false)
    (ms : List ℕ) (o m : ℕ) (ho : o.testBit idx = false) (hm : m.testBit idx = false) :
    let res := ms.foldl (fun (acc : ℕ × ℕ) k =>
      let c := (b <<< k) &&& mask
      (acc.1 ||| c, acc.2 ||| (acc.1 &&& c))) (o, m)
    res.1.testBit idx = false ∧ res.2.testBit idx = false := by
  induction ms generalizing o m with
  | nil => exact ⟨ho, hm⟩
  | cons k rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · simp [Nat.testBit_or, Nat.testBit_and, ho, hmask]
    · simp [Nat.testBit_or, Nat.testBit_and, hm, ho, hmask]

lemma testBit_birth_expr (one prev many idx : ℕ) :
    (one ^^^ (one &&& (prev ||| many))).testBit idx =
      (one.testBit idx && !prev.testBit idx && !many.testBit idx) := by
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  cases one.testBit idx <;> cases prev.testBit idx <;> cases many.testBit idx <;> rfl

structure CornerSpec where
  A : ℕ
  B : ℕ
  pitch : ℕ
  v1 : ℤ
  v2 : ℤ
  proj : Cell → Cell
  unproj : Cell → Cell
  hBp : B + 7 ≤ pitch
  hv1 : 0 ≤ v1 ∧ v1 ≤ 6
  hv2 : 0 ≤ v2 ∧ v2 ≤ 6
  hproj_add : ∀ p q, proj (p + q) = proj p + proj q
  hproj_inv : ∀ p, unproj (proj p) = p
  hunproj_inv : ∀ u, proj (unproj u) = u
  hmoves : ∀ d ∈ knightList,
    0 ≤ v1 - (proj d).1 ∧ v1 - (proj d).1 ≤ 6 ∧
    0 ≤ v2 - (proj d).2 ∧ v2 - (proj d).2 ≤ 6

def CornerSpec.mask (S : CornerSpec) : ℕ := mkMask S.A S.B S.pitch
def CornerSpec.own (S : CornerSpec) : ℕ := S.v1.toNat * S.pitch + S.v2.toNat
def CornerSpec.moves (S : CornerSpec) : List ℕ :=
  knightList.map fun d =>
    (S.v1 - (S.proj d).1).toNat * S.pitch + (S.v2 - (S.proj d).2).toNat

def CornerSpec.cellAt (S : CornerSpec) (t : ℕ) (a b : ℕ) : Cell :=
  S.unproj (S.v1 * (t : ℤ) - (a : ℤ), S.v2 * (t : ℤ) - (b : ℤ))

def CornerSpec.Matches (S : CornerSpec) (t : ℕ) (B H : Cell → Bool) (st : ℕ × ℕ) : Prop :=
  (∀ i, S.mask.testBit i = false → st.1.testBit i = false ∧ st.2.testBit i = false) ∧
  (∀ a b : ℕ, a ≤ S.A → b ≤ S.B →
    st.1.testBit (a * S.pitch + b) = B (S.cellAt t a b) ∧
    st.2.testBit (a * S.pitch + b) = H (S.cellAt t a b))

lemma CornerSpec.proj_cellAt (S : CornerSpec) (t a b : ℕ) :
    S.proj (S.cellAt t a b) = (S.v1 * (t : ℤ) - (a : ℤ), S.v2 * (t : ℤ) - (b : ℤ)) :=
  S.hunproj_inv _

lemma CornerSpec.proj_neg (S : CornerSpec) (d : Cell) : S.proj (-d) = -S.proj d := by
  have hz : S.proj (0, 0) = (0, 0) := by
    have h0 := S.hproj_add (0, 0) (0, 0)
    have hzz : ((0 : ℤ), (0 : ℤ)) + ((0 : ℤ), (0 : ℤ)) = (0, 0) := rfl
    rw [hzz] at h0
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    ext <;> omega
  have h0 := S.hproj_add d (-d)
  have hsum : d + (-d) = (0, 0) := by ext <;> simp
  rw [hsum, hz] at h0
  have h1 := congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  simp only [Prod.fst_add, Prod.snd_add] at h1 h2
  ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> omega

lemma CornerSpec.cellAt_sub_eq (S : CornerSpec) (t a b : ℕ) {d : Cell}
    (hd : d ∈ knightList)
    (ha : (S.v1 - (S.proj d).1).toNat ≤ a)
    (hb : (S.v2 - (S.proj d).2).toNat ≤ b) :
    S.cellAt (t + 1) a b + (-d) =
      S.cellAt t (a - (S.v1 - (S.proj d).1).toNat) (b - (S.v2 - (S.proj d).2).toNat) := by
  have hm := S.hmoves d hd
  rw [← S.hproj_inv (S.cellAt (t + 1) a b + (-d)), ← S.hproj_inv (S.cellAt t _ _)]
  congr 1
  rw [S.hproj_add, S.proj_neg, S.proj_cellAt, S.proj_cellAt]
  have hda : ((S.v1 - (S.proj d).1).toNat : ℤ) = S.v1 - (S.proj d).1 := Int.toNat_of_nonneg hm.1
  have hdb : ((S.v2 - (S.proj d).2).toNat : ℤ) = S.v2 - (S.proj d).2 := Int.toNat_of_nonneg hm.2.2.1
  have hca : ((a - (S.v1 - (S.proj d).1).toNat : ℕ) : ℤ) = (a : ℤ) - ((S.v1 - (S.proj d).1).toNat : ℤ) :=
    Nat.cast_sub ha
  have hcb : ((b - (S.v2 - (S.proj d).2).toNat : ℕ) : ℤ) = (b : ℤ) - ((S.v2 - (S.proj d).2).toNat : ℤ) :=
    Nat.cast_sub hb
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, hca, hcb, hda, hdb] <;>
    push_cast <;> ring

lemma CornerSpec.shift_zero_of_lt (S : CornerSpec) {x : ℕ}
    (hclean : ∀ i, S.mask.testBit i = false → x.testBit i = false)
    {a b da db : ℕ} (hb : b ≤ S.B) (hdb6 : db ≤ 6) (hlt : a < da ∨ b < db) :
    (x <<< (da * S.pitch + db)).testBit (a * S.pitch + b) = false := by
  have hBp : S.B < S.pitch := by have := S.hBp; omega
  have hbp : b < S.pitch := by omega
  rw [Nat.testBit_shiftLeft]
  by_cases hle : da * S.pitch + db ≤ a * S.pitch + b
  · rw [decide_eq_true hle, Bool.true_and]
    rcases hlt with ha | hblt
    · exfalso
      have h1 : (a + 1) * S.pitch ≤ da * S.pitch := Nat.mul_le_mul_right S.pitch ha
      have h2 : (a + 1) * S.pitch = a * S.pitch + S.pitch := by ring
      omega
    · have ha_gt : da < a := by
        by_contra h
        have h1 : a * S.pitch ≤ da * S.pitch := Nat.mul_le_mul_right S.pitch (by omega)
        omega
      have h1 : (a - da - 1) * S.pitch + S.pitch + da * S.pitch = a * S.pitch := by
        have hadd : (a - da - 1) + 1 + da = a := by omega
        calc (a - da - 1) * S.pitch + S.pitch + da * S.pitch
            = ((a - da - 1) + 1 + da) * S.pitch := by ring
          _ = a * S.pitch := by rw [hadd]
      have h2 : a * S.pitch + b = (a - da - 1) * S.pitch + (S.pitch + b - db) + (da * S.pitch + db) := by
        have hsp : db ≤ S.pitch + b := by have := S.hBp; omega
        omega
      have hsub : a * S.pitch + b - (da * S.pitch + db) =
          (a - da - 1) * S.pitch + (S.pitch + b - db) := Nat.sub_eq_of_eq_add h2
      rw [hsub]
      apply hclean
      unfold CornerSpec.mask
      rw [mkMask_testBit hBp (by have := S.hBp; omega)]
      have : ¬ S.pitch + b - db ≤ S.B := by have := S.hBp; omega
      simp [this]
  · rw [decide_eq_false hle, Bool.false_and]

lemma CornerSpec.step_sound (S : CornerSpec) {t : ℕ} {B H : Cell → Bool} {st : ℕ × ℕ}
    (hm : S.Matches t B H st)
    (hBneg : ∀ a b : ℕ, a ≤ S.A → b ≤ S.B → ∀ d ∈ knightList,
      (a < (S.v1 - (S.proj d).1).toNat ∨ b < (S.v2 - (S.proj d).2).toNat) →
      B (S.cellAt (t + 1) a b + (-d)) = false)
    (hHneg : ∀ a b : ℕ, a ≤ S.A → b ≤ S.B →
      (a < S.v1.toNat ∨ b < S.v2.toNat) →
      H (S.cellAt (t + 1) a b) = false) :
    S.Matches (t + 1) (stepB B H) (stepH B H) (stepCorner S.mask S.own S.moves st) := by
  constructor
  · intro i hi
    unfold stepCorner
    dsimp only
    have hfc := foldl_count_clean st.1 S.mask i hi S.moves 0 0 (Nat.zero_testBit i) (Nat.zero_testBit i)
    dsimp only at hfc
    have hp0 : ((st.2 <<< S.own) &&& S.mask).testBit i = false := by
      rw [Nat.testBit_and, hi, Bool.and_false]
    constructor
    · rw [testBit_birth_expr, hfc.1]; rfl
    · rw [Nat.testBit_or, hp0, hfc.1]; rfl
  · intro a b ha hb
    have hBp : S.B < S.pitch := by have := S.hBp; omega
    have hbp : b < S.pitch := by omega
    set idx := a * S.pitch + b
    have hmask : S.mask.testBit idx = true := by
      unfold CornerSpec.mask
      rw [mkMask_testBit hBp hbp]
      exact decide_eq_true ⟨ha, hb⟩
    have hprev : ((st.2 <<< S.own) &&& S.mask).testBit idx = H (S.cellAt (t + 1) a b) := by
      rw [Nat.testBit_and, hmask, Bool.and_true]
      by_cases hlt : a < S.v1.toNat ∨ b < S.v2.toNat
      · rw [hHneg a b ha hb hlt]
        exact S.shift_zero_of_lt (fun i hi => (hm.1 i hi).2) hb (by have := S.hv2; omega) hlt
      · have hge1 : S.v1.toNat ≤ a := by omega
        have hge2 : S.v2.toNat ≤ b := by omega
        have hle : S.own ≤ idx := by
          unfold CornerSpec.own idx
          have : S.v1.toNat * S.pitch ≤ a * S.pitch := Nat.mul_le_mul_right S.pitch hge1
          omega
        have hsub : idx - S.own = (a - S.v1.toNat) * S.pitch + (b - S.v2.toNat) := by
          unfold CornerSpec.own idx
          have h1 : (a - S.v1.toNat) * S.pitch + S.v1.toNat * S.pitch = a * S.pitch := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hge1]
          omega
        rw [Nat.testBit_shiftLeft, decide_eq_true hle, Bool.true_and, hsub]
        have hcell : S.cellAt t (a - S.v1.toNat) (b - S.v2.toNat) = S.cellAt (t + 1) a b := by
          rw [← S.hproj_inv (S.cellAt t _ _), ← S.hproj_inv (S.cellAt (t + 1) a b)]
          congr 1
          rw [S.proj_cellAt, S.proj_cellAt]
          have hv1 : (S.v1.toNat : ℤ) = S.v1 := Int.toNat_of_nonneg S.hv1.1
          have hv2 : (S.v2.toNat : ℤ) = S.v2 := Int.toNat_of_nonneg S.hv2.1
          have hca : ((a - S.v1.toNat : ℕ) : ℤ) = (a : ℤ) - (S.v1.toNat : ℤ) := Nat.cast_sub hge1
          have hcb : ((b - S.v2.toNat : ℕ) : ℤ) = (b : ℤ) - (S.v2.toNat : ℤ) := Nat.cast_sub hge2
          ext <;> simp only [hca, hcb, hv1, hv2] <;> push_cast <;> ring
        rw [(hm.2 (a - S.v1.toNat) (b - S.v2.toNat) (by omega) (by omega)).2, hcell]
    have hmv : ∀ d ∈ knightList,
        ((st.1 <<< ((S.v1 - (S.proj d).1).toNat * S.pitch + (S.v2 - (S.proj d).2).toNat)) &&& S.mask).testBit idx =
          B (S.cellAt (t + 1) a b + (-d)) := by
      intro d hd
      rw [Nat.testBit_and, hmask, Bool.and_true]
      set da := (S.v1 - (S.proj d).1).toNat
      set db := (S.v2 - (S.proj d).2).toNat
      have hdm := S.hmoves d hd
      by_cases hlt : a < da ∨ b < db
      · rw [hBneg a b ha hb d hd hlt]
        exact S.shift_zero_of_lt (fun i hi => (hm.1 i hi).1) hb (by omega) hlt
      · have hge1 : da ≤ a := by omega
        have hge2 : db ≤ b := by omega
        have hle : da * S.pitch + db ≤ idx := by
          unfold idx
          have : da * S.pitch ≤ a * S.pitch := Nat.mul_le_mul_right S.pitch hge1
          omega
        have hsub : idx - (da * S.pitch + db) = (a - da) * S.pitch + (b - db) := by
          unfold idx
          have h1 : (a - da) * S.pitch + da * S.pitch = a * S.pitch := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hge1]
          omega
        rw [Nat.testBit_shiftLeft, decide_eq_true hle, Bool.true_and, hsub]
        rw [S.cellAt_sub_eq t a b hd hge1 hge2]
        exact (hm.2 (a - da) (b - db) (by omega) (by omega)).1
    have hcnt : (S.moves.filter (fun k => ((st.1 <<< k) &&& S.mask).testBit idx)).length =
        hitCount B (S.cellAt (t + 1) a b) := by
      unfold CornerSpec.moves hitCount
      rw [List.filter_map, List.length_map]
      simp only [Function.comp_def]
      have heq1 : (knightList.filter (fun d =>
          ((st.1 <<< ((S.v1 - (S.proj d).1).toNat * S.pitch + (S.v2 - (S.proj d).2).toNat)) &&& S.mask).testBit idx)) =
          knightList.filter (fun d => B (S.cellAt (t + 1) a b + (-d))) := by
        apply List.filter_congr
        intro d hd
        exact hmv d hd
      rw [heq1]
      have hmap : knightList.map (fun d => -d) =
          [(-2, -1), (-1, -2), (1, -2), (2, -1), (2, 1), (1, 2), (-1, 2), (-2, 1)] := by decide
      have hperm : (knightList.map (fun d => -d)).Perm knightList := by
        rw [hmap]; decide
      have hf := (hperm.filter (fun d => B (S.cellAt (t + 1) a b + d))).length_eq
      rw [List.filter_map, List.length_map] at hf
      simpa only [Function.comp_def] using hf
    have hany : decide (1 ≤ hitCount B (S.cellAt (t + 1) a b)) =
        knightList.any (fun d => B (S.cellAt (t + 1) a b + d)) := by
      unfold hitCount
      by_cases h : knightList.any (fun d => B (S.cellAt (t + 1) a b + d)) = true
      · rw [h]
        rw [List.any_eq_true] at h
        obtain ⟨d, hd, hbd⟩ := h
        have hmem : d ∈ knightList.filter (fun d => B (S.cellAt (t + 1) a b + d)) :=
          List.mem_filter.mpr ⟨hd, hbd⟩
        have hpos : 0 < (knightList.filter (fun d => B (S.cellAt (t + 1) a b + d))).length :=
          List.length_pos_of_mem hmem
        exact decide_eq_true (by omega)
      · have hf : knightList.any (fun d => B (S.cellAt (t + 1) a b + d)) = false := by
          cases hv : knightList.any (fun d => B (S.cellAt (t + 1) a b + d)) <;> simp_all
        rw [hf]
        have hempty : knightList.filter (fun d => B (S.cellAt (t + 1) a b + d)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro d hd hbd
          have : knightList.any (fun d => B (S.cellAt (t + 1) a b + d)) = true :=
            List.any_eq_true.mpr ⟨d, hd, hbd⟩
          rw [hf] at this; exact Bool.noConfusion this
        rw [hempty]; decide
    unfold stepCorner
    dsimp only
    have hfc := foldl_count_testBit st.1 S.mask idx S.moves 0 0
    dsimp only at hfc
    rw [Nat.zero_testBit, Bool.false_or, Bool.false_and, Bool.false_or, hcnt] at hfc
    constructor
    · rw [testBit_birth_expr, hfc.1, hfc.2, hprev]
      unfold stepB
      set c := hitCount B (S.cellAt (t + 1) a b)
      cases H (S.cellAt (t + 1) a b)
      · by_cases h1 : c = 1
        · rw [h1]; decide
        · by_cases h0 : c = 0
          · rw [h0]; decide
          · have hge1 : 1 ≤ c := by omega
            have hge2 : 2 ≤ c := by omega
            simp [h1, hge1, hge2]
      · simp
    · rw [Nat.testBit_or, hprev, hfc.1, hany]
      rfl

lemma testBit_one_eq_decide (i : ℕ) : (1 : ℕ).testBit i = decide (i = 0) := by
  cases i with
  | zero => decide
  | succ i => simp [Nat.testBit_succ]

def spec56 : CornerSpec where
  A := 112
  B := 168
  pitch := 176
  v1 := 2
  v2 := 3
  proj := fun p => (p.1, p.1 + p.2)
  unproj := fun u => (u.1, u.2 - u.1)
  hBp := by decide
  hv1 := by decide
  hv2 := by decide
  hproj_add := fun p q => by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  hproj_inv := fun p => by ext <;> dsimp only <;> ring
  hunproj_inv := fun u => by ext <;> dsimp only <;> ring
  hmoves := by
    intro d hd
    simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma spec56_matches (t : ℕ) :
    spec56.Matches t (baseBH t).1 (baseBH t).2
      (iterCorner spec56.mask spec56.own spec56.moves t (1, 1)) := by
  induction t with
  | zero =>
    constructor
    · intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        have : spec56.mask.testBit 0 = true := by
          have := mkMask_testBit (A := 112) (B := 168) (pitch := 176) (a := 0) (b := 0)
            (by decide) (by decide)
          simpa [CornerSpec.mask, spec56] using this
        rw [this] at hi; exact Bool.noConfusion hi
      · simp [iterCorner, testBit_one_eq_decide, hi0]
    · intro a b ha hb
      have hcell : spec56.cellAt 0 a b = (-(a : ℤ), (a : ℤ) - (b : ℤ)) := by
        unfold CornerSpec.cellAt spec56; ext <;> dsimp only <;> omega
      rw [hcell]
      simp only [iterCorner, baseBH, evolve, originB]
      have hbit : (1 : ℕ).testBit (a * 176 + b) = decide (a = 0 ∧ b = 0) := by
        rw [testBit_one_eq_decide]
        by_cases h0 : a = 0 ∧ b = 0
        · rw [h0.1, h0.2]; decide
        · have hne : a * 176 + b ≠ 0 := by omega
          simp [h0]
      have hdec : decide ((-(a : ℤ), (a : ℤ) - (b : ℤ)) = (0, 0)) = decide (a = 0 ∧ b = 0) := by
        by_cases h0 : a = 0 ∧ b = 0
        · rw [h0.1, h0.2]; decide
        · simp [h0]; omega
      exact ⟨by simpa [spec56] using hbit.trans hdec.symm,
             by simpa [spec56] using hbit.trans hdec.symm⟩
  | succ t ih =>
    have hiter : iterCorner spec56.mask spec56.own spec56.moves (t + 1) (1, 1) =
        stepCorner spec56.mask spec56.own spec56.moves
          (iterCorner spec56.mask spec56.own spec56.moves t (1, 1)) := by
      have := iterCorner_add spec56.mask spec56.own spec56.moves t 1 (1, 1)
      simpa [iterCorner] using this
    rw [hiter]
    apply spec56.step_sound ih
    · intro a b ha hb d hd hlt
      cases hv : (baseBH t).1 (spec56.cellAt (t + 1) a b + (-d)) with
      | false => rfl
      | true =>
        exfalso
        have hbd := baseB_inD t _ hv
        have h1 : (spec56.cellAt (t + 1) a b + (-d)).1 ≤ 2 * (t : ℤ) :=
          le_trans (le_abs_self _) hbd.1
        have h2 : (spec56.cellAt (t + 1) a b + (-d)).1 + (spec56.cellAt (t + 1) a b + (-d)).2 ≤
            3 * (t : ℤ) := le_trans (add_le_add (le_abs_self _) (le_abs_self _)) hbd.2.2
        have hdm := spec56.hmoves d hd
        unfold CornerSpec.cellAt spec56 at h1 h2
        dsimp only [spec56] at hlt hdm
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at h1 h2
        push_cast at h1 h2
        omega
    · intro a b ha hb hlt
      cases hv : (baseBH t).2 (spec56.cellAt (t + 1) a b) with
      | false => rfl
      | true =>
        exfalso
        have hbd := baseH_inD t _ hv
        have h1 : (spec56.cellAt (t + 1) a b).1 ≤ 2 * (t : ℤ) :=
          le_trans (le_abs_self _) hbd.1
        have h2 : (spec56.cellAt (t + 1) a b).1 + (spec56.cellAt (t + 1) a b).2 ≤ 3 * (t : ℤ) :=
          le_trans (add_le_add (le_abs_self _) (le_abs_self _)) hbd.2.2
        unfold CornerSpec.cellAt spec56 at h1 h2
        dsimp only [spec56] at h1 h2 hlt
        push_cast at h1 h2
        omega

def wall56State : ℕ × ℕ :=
  iterCorner spec56.mask spec56.own spec56.moves 128 (1, 1)

lemma reset56_cycle :
    iterCorner spec56.mask spec56.own spec56.moves (57 + 128) (1, 1) =
      iterCorner spec56.mask spec56.own spec56.moves 57 (1, 1) := by
  decide +kernel

lemma reset56_B_128 : wall56State.1 = 1 := by
  decide +kernel

lemma old_corner_eq {k : ℕ} (hk : 8 ≤ k) (a b : ℕ) (ha : a ≤ 112) (hb : b ≤ 168) :
    (baseBH (2 ^ k)).2 (2 * (2 : ℤ) ^ k - (a : ℤ), (2 : ℤ) ^ k + (a : ℤ) - (b : ℤ)) =
      wall56State.2.testBit (a * 176 + b) := by
  have hT : 256 ≤ 2 ^ k := by
    have : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  have hmod : 128 ∣ 2 ^ k := by
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 7 := ⟨k - 7, by omega⟩
    rw [pow_add]
    exact dvd_mul_left (2 ^ 7) (2 ^ r)
  have hper := iterCorner_periodic (mask := spec56.mask) (own := spec56.own)
    (moves := spec56.moves) (st := (1, 1)) (r := 57) (per := 128) (by decide) reset56_cycle (2 ^ k) (by omega)
  have hrem : 57 + (2 ^ k - 57) % 128 = 128 := by
    obtain ⟨q, hq⟩ := hmod
    have hqpos : 2 ≤ q := by omega
    have hsub : 2 ^ k - 57 = (q - 1) * 128 + 71 := by omega
    rw [hsub, Nat.mul_add_mod_self_right]
  rw [hrem] at hper
  have hm := (spec56_matches (2 ^ k)).2 a b ha hb
  rw [hper] at hm
  have hcell : spec56.cellAt (2 ^ k) a b =
      (2 * (2 : ℤ) ^ k - (a : ℤ), (2 : ℤ) ^ k + (a : ℤ) - (b : ℤ)) := by
    unfold CornerSpec.cellAt spec56
    apply Prod.ext <;> dsimp only <;> push_cast <;> ring
  rw [hcell] at hm
  exact hm.2.symm

end BentCorner


namespace BentBox

open BentCore BentCorner

def boxOff : ℤ := 116
def boxMax : ℕ := 232
def boxPitch : ℕ := 236

def boxMask : ℕ := mkMask boxMax boxMax boxPitch

def shiftMask (b : ℕ) (isL : Bool) (k : ℕ) : ℕ :=
  (if isL then b <<< k else b >>> k) &&& boxMask

def boxShifts : List (Bool × ℕ) :=
  [(true, 2 * boxPitch + 1), (true, 2 * boxPitch - 1),
   (true, boxPitch + 2), (true, boxPitch - 2),
   (false, boxPitch - 2), (false, boxPitch + 2),
   (false, 2 * boxPitch - 1), (false, 2 * boxPitch + 1)]

def boxOffsets : List Cell :=
  [(-1, -2), (1, -2), (-2, -1), (2, -1), (-2, 1), (2, 1), (-1, 2), (1, 2)]

def boxPairs : List ((Bool × ℕ) × Cell) :=
  [((true, 2 * boxPitch + 1), (-1, -2)),
   ((true, 2 * boxPitch - 1), (1, -2)),
   ((true, boxPitch + 2), (-2, -1)),
   ((true, boxPitch - 2), (2, -1)),
   ((false, boxPitch - 2), (-2, 1)),
   ((false, boxPitch + 2), (2, 1)),
   ((false, 2 * boxPitch - 1), (-1, 2)),
   ((false, 2 * boxPitch + 1), (1, 2))]

def stepBox (st : ℕ × ℕ) : ℕ × ℕ :=
  let (b, h) := st
  let (one, many) := boxShifts.foldl (fun (acc : ℕ × ℕ) s =>
    let c := shiftMask b s.1 s.2
    (acc.1 ||| c, acc.2 ||| (acc.1 &&& c))) (0, 0)
  (one ^^^ (one &&& (h ||| many)), h ||| one)

def iterBox : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, st => st
  | n + 1, st => iterBox n (stepBox st)

def traceBox : ℕ → ℕ × ℕ → List (ℕ × ℕ)
  | 0, st => [st]
  | n + 1, st => st :: traceBox n (stepBox st)

lemma traceBox_getD (n : ℕ) (st : ℕ × ℕ) (t : ℕ) (ht : t ≤ n) :
    (traceBox n st).getD t (0, 0) = iterBox t st := by
  induction t generalizing n st with
  | zero => cases n <;> rfl
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n => exact ih n (stepBox st) (by omega)

lemma iterBox_add (m n : ℕ) (st : ℕ × ℕ) :
    iterBox (m + n) st = iterBox n (iterBox m st) := by
  induction m generalizing st with
  | zero => simp [iterBox]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (stepBox st)

def traceCorner (mask own : ℕ) (moves : List ℕ) : ℕ → ℕ × ℕ → List (ℕ × ℕ)
  | 0, st => [st]
  | n + 1, st => st :: traceCorner mask own moves n (stepCorner mask own moves st)

lemma traceCorner_getD (mask own : ℕ) (moves : List ℕ) (n : ℕ) (st : ℕ × ℕ) (t : ℕ) (ht : t ≤ n) :
    (traceCorner mask own moves n st).getD t (0, 0) = iterCorner mask own moves t st := by
  induction t generalizing n st with
  | zero => cases n <;> rfl
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n => exact ih n (stepCorner mask own moves st) (by omega)

def boxIdx (p : Cell) : ℕ :=
  (p.2 + boxOff).toNat * boxPitch + (p.1 + boxOff).toNat

def originBoxBit : ℕ := 1 <<< (116 * boxPitch + 116)

/-- Pure-Nat construction of `wallBox` from `wall56State.2` (zero Int ops!). -/
def buildWallBox : ℕ :=
  let w := wall56State.2
  (List.range 113).foldl (fun acc a =>
    let row := w >>> (a * 176)
    let bLim := min 169 (117 + a)
    (List.range bLim).foldl (fun acc2 b =>
      if row.testBit b then
        acc2 ||| (1 <<< ((116 + a - b) * boxPitch + (116 - a)))
      else acc2) acc) 0

def baseBox0 : ℕ × ℕ := (originBoxBit, originBoxBit)
def copyBox0 : ℕ × ℕ := (originBoxBit, buildWallBox)

def copyBH (T : ℕ) (t : ℕ) : (Cell → Bool) × (Cell → Bool) :=
  evolve originB (fun p => (baseBH T).2 (p + (2 * (T : ℤ), (T : ℤ)))) t

lemma copyB_inD (T t : ℕ) (p : Cell) (hp : (copyBH T t).1 p = true) : inD t p :=
  evolve_B_inD (by intro q hq; simp [originB] at hq; subst hq; simp [inD]) t p hp

lemma boxMask_testBit {ix iy : ℕ} (hix : ix < boxPitch) :
    boxMask.testBit (iy * boxPitch + ix) = decide (iy ≤ boxMax ∧ ix ≤ boxMax) :=
  mkMask_testBit (by decide) hix

lemma boxMask_testBit_of_bounds {x y : ℤ}
    (hx1 : -116 ≤ x) (hx2 : x ≤ 116) (hy1 : -116 ≤ y) (hy2 : y ≤ 116) :
    boxMask.testBit (boxIdx (x, y)) = true := by
  unfold boxIdx boxOff
  rw [boxMask_testBit (by unfold boxPitch; omega)]
  exact decide_eq_true ⟨by unfold boxMax; omega, by unfold boxMax; omega⟩

lemma foldl_box_count_testBit (b idx : ℕ) (ms : List (Bool × ℕ)) (o m : ℕ) :
    let res := ms.foldl (fun (acc : ℕ × ℕ) s =>
      let c := shiftMask b s.1 s.2
      (acc.1 ||| c, acc.2 ||| (acc.1 &&& c))) (o, m)
    let cnt := (ms.filter (fun s => (shiftMask b s.1 s.2).testBit idx)).length
    res.1.testBit idx = (o.testBit idx || decide (1 ≤ cnt)) ∧
    res.2.testBit idx = (m.testBit idx || (o.testBit idx && decide (1 ≤ cnt)) || decide (2 ≤ cnt)) :=
  foldl_bit_count (fun s => shiftMask b s.1 s.2) idx ms o m

lemma foldl_box_clean (b idx : ℕ) (hmask : boxMask.testBit idx = false)
    (ms : List (Bool × ℕ)) (o m : ℕ) (ho : o.testBit idx = false) (hm : m.testBit idx = false) :
    let res := ms.foldl (fun (acc : ℕ × ℕ) s =>
      let c := shiftMask b s.1 s.2
      (acc.1 ||| c, acc.2 ||| (acc.1 &&& c))) (o, m)
    res.1.testBit idx = false ∧ res.2.testBit idx = false := by
  induction ms generalizing o m with
  | nil => exact ⟨ho, hm⟩
  | cons s rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · unfold shiftMask; simp [Nat.testBit_or, Nat.testBit_and, ho, hmask]
    · unfold shiftMask; simp [Nat.testBit_or, Nat.testBit_and, hm, ho, hmask]

def BoxMatches (B H : Cell → Bool) (st : ℕ × ℕ) : Prop :=
  (∀ i, boxMask.testBit i = false → st.1.testBit i = false ∧ st.2.testBit i = false) ∧
  (∀ x y : ℤ, -116 ≤ x → x ≤ 116 → -116 ≤ y → y ≤ 116 →
    st.1.testBit (boxIdx (x, y)) = B (x, y)) ∧
  (∀ p : Cell, inD 56 p → st.2.testBit (boxIdx p) = H p)

lemma boxIdx_decode {i : ℕ} (hi : boxMask.testBit i = true) :
    let iy := i / boxPitch
    let ix := i % boxPitch
    iy ≤ boxMax ∧ ix ≤ boxMax ∧ i = iy * boxPitch + ix := by
  have hdiv : i = (i / boxPitch) * boxPitch + i % boxPitch := by
    have := Nat.div_add_mod i boxPitch
    rw [Nat.mul_comm] at this
    omega
  have hmod : i % boxPitch < boxPitch := Nat.mod_lt i (by decide)
  have hmb := boxMask_testBit hmod (iy := i / boxPitch)
  rw [← hdiv, hi] at hmb
  have hcond := of_decide_eq_true hmb.symm
  exact ⟨hcond.1, hcond.2, hdiv⟩

lemma testBit_shiftLeft_eq {b k idx : ℕ} (hle : k ≤ idx) :
    (b <<< k).testBit idx = b.testBit (idx - k) := by
  rw [Nat.testBit_shiftLeft, decide_eq_true hle, Bool.true_and]

lemma shiftMask_eq_B {b : ℕ} {B : Cell → Bool}
    (hb : ∀ x y : ℤ, -116 ≤ x → x ≤ 116 → -116 ≤ y → y ≤ 116 →
      b.testBit (boxIdx (x, y)) = B (x, y))
    {x y : ℤ} (hx1 : -114 ≤ x) (hx2 : x ≤ 114) (hy1 : -114 ≤ y) (hy2 : y ≤ 114)
    {s : Bool × ℕ} {d : Cell} (hpair : (s, d) ∈ boxPairs) :
    (shiftMask b s.1 s.2).testBit (boxIdx (x, y)) = B ((x, y) + d) := by
  have hmask := boxMask_testBit_of_bounds (x := x) (y := y) (by omega) (by omega) (by omega) (by omega)
  unfold shiftMask
  rw [Nat.testBit_and, hmask, Bool.and_true]
  simp only [boxPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpair
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [↓reduceIte, Bool.false_eq_true, Prod.mk_add_mk]
    first
    | (rw [testBit_shiftLeft_eq (by unfold boxIdx boxOff boxPitch; dsimp only; omega)]
       rw [← hb _ _ (by omega) (by omega) (by omega) (by omega)]
       apply congrArg b.testBit; unfold boxIdx boxOff boxPitch; dsimp only; omega)
    | (rw [Nat.testBit_shiftRight]
       rw [← hb _ _ (by omega) (by omega) (by omega) (by omega)]
       apply congrArg b.testBit; unfold boxIdx boxOff boxPitch; dsimp only; omega)

lemma shiftMask_zero_rim {b : ℕ} {B : Cell → Bool} {t : ℕ} (ht : t < 56)
    (hclean : ∀ i, boxMask.testBit i = false → b.testBit i = false)
    (hb : ∀ x y : ℤ, -116 ≤ x → x ≤ 116 → -116 ≤ y → y ≤ 116 →
      b.testBit (boxIdx (x, y)) = B (x, y))
    (hD : ∀ p, B p = true → inD t p)
    {x y : ℤ} (hx1 : -116 ≤ x) (hx2 : x ≤ 116) (hy1 : -116 ≤ y) (hy2 : y ≤ 116)
    (hrim : x < -114 ∨ 114 < x ∨ y < -114 ∨ 114 < y)
    {s : Bool × ℕ} (hs : s ∈ boxShifts) :
    (shiftMask b s.1 s.2).testBit (boxIdx (x, y)) = false := by
  have hsupp : ∀ j, b.testBit j = true →
      ∃ ix iy : ℕ, 6 ≤ ix ∧ ix ≤ 226 ∧ 6 ≤ iy ∧ iy ≤ 226 ∧ j = iy * boxPitch + ix := by
    intro j hj
    have hmask : boxMask.testBit j = true := by
      cases hv : boxMask.testBit j with
      | true => rfl
      | false => rw [hclean j hv] at hj; exact Bool.noConfusion hj
    obtain ⟨hiy, hix, hjeq⟩ := boxIdx_decode hmask
    unfold boxMax at hiy hix
    unfold boxPitch at hiy hix hjeq
    set ix := j % 236
    set iy := j / 236
    have hbj : b.testBit (boxIdx ((ix : ℤ) - 116, (iy : ℤ) - 116)) = true := by
      have heq : boxIdx ((ix : ℤ) - 116, (iy : ℤ) - 116) = j := by
        unfold boxIdx boxOff boxPitch; dsimp only; omega
      rwa [heq]
    rw [hb _ _ (by omega) (by omega) (by omega) (by omega)] at hbj
    have hd := hD _ hbj
    obtain ⟨hd1, hd2, _⟩ := hd
    dsimp only at hd1 hd2
    rw [abs_le] at hd1 hd2
    refine ⟨ix, iy, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · unfold boxPitch; exact hjeq
  cases hv : (shiftMask b s.1 s.2).testBit (boxIdx (x, y)) with
  | false => rfl
  | true =>
    exfalso
    unfold shiftMask at hv
    rw [Nat.testBit_and, Bool.and_eq_true] at hv
    have hb1 := hv.1
    simp only [boxShifts, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [↓reduceIte, Bool.false_eq_true] at hb1
      first
      | (rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hb1
         obtain ⟨ix, iy, h1, h2, h3, h4, hjeq⟩ := hsupp _ hb1.2
         unfold boxIdx boxOff boxPitch at hb1 hjeq
         dsimp only at hb1 hjeq
         omega)
      | (rw [Nat.testBit_shiftRight] at hb1
         obtain ⟨ix, iy, h1, h2, h3, h4, hjeq⟩ := hsupp _ hb1
         unfold boxIdx boxOff boxPitch at hjeq
         dsimp only at hjeq
         omega)

lemma stepBox_sound {t : ℕ} (ht : t < 56) {B H : Cell → Bool} {st : ℕ × ℕ}
    (hD : ∀ p, B p = true → inD t p)
    (hm : BoxMatches B H st) :
    BoxMatches (stepB B H) (stepH B H) (stepBox st) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold stepBox
    dsimp only
    have hfc := foldl_box_clean st.1 i hi boxShifts 0 0 (Nat.zero_testBit i) (Nat.zero_testBit i)
    dsimp only at hfc
    have hh0 : st.2.testBit i = false := (hm.1 i hi).2
    constructor
    · rw [testBit_birth_expr, hfc.1]; rfl
    · rw [Nat.testBit_or, hh0, hfc.1]; rfl
  · intro x y hx1 hx2 hy1 hy2
    set idx := boxIdx (x, y)
    unfold stepBox
    dsimp only
    have hfc := foldl_box_count_testBit st.1 idx boxShifts 0 0
    dsimp only at hfc
    rw [Nat.zero_testBit, Bool.false_or, Bool.false_and, Bool.false_or] at hfc
    by_cases hrim : x < -114 ∨ 114 < x ∨ y < -114 ∨ 114 < y
    · have hempty : boxShifts.filter (fun s => (shiftMask st.1 s.1 s.2).testBit idx) = [] := by
        rw [List.filter_eq_nil_iff]
        intro s hs hst
        have hz := shiftMask_zero_rim ht (fun i hi => (hm.1 i hi).1) hm.2.1 hD hx1 hx2 hy1 hy2 hrim hs
        rw [hz] at hst; exact Bool.noConfusion hst
      rw [hempty, List.length_nil] at hfc
      rw [testBit_birth_expr, hfc.1]
      have hB0 : stepB B H (x, y) = false := by
        cases hstep : stepB B H (x, y) with
        | false => rfl
        | true =>
          exfalso
          simp only [stepB, Bool.and_eq_true, decide_eq_true_eq] at hstep
          have hpos : 0 < (knightList.filter (fun d => B ((x, y) + d))).length := by
            unfold hitCount at hstep; omega
          obtain ⟨d, hd⟩ := List.exists_mem_of_length_pos hpos
          rw [List.mem_filter] at hd
          have hq := inD_step (hD _ hd.2) (knightList_neg hd.1)
          have heq : (x, y) + d + (-d) = (x, y) := by abel
          rw [heq] at hq
          obtain ⟨hq1, hq2, _⟩ := hq
          dsimp only at hq1 hq2
          rw [abs_le] at hq1 hq2
          omega
      rw [hB0]; rfl
    · have hinx : -114 ≤ x ∧ x ≤ 114 := by omega
      have hiny : -114 ≤ y ∧ y ≤ 114 := by omega
      have hcnt : (boxShifts.filter (fun s => (shiftMask st.1 s.1 s.2).testBit idx)).length =
          hitCount B (x, y) := by
        have hmap1 : boxPairs.map Prod.fst = boxShifts := rfl
        have hmap2 : boxPairs.map Prod.snd = boxOffsets := rfl
        have heq1 : (boxShifts.filter (fun s => (shiftMask st.1 s.1 s.2).testBit idx)).length =
            (boxPairs.filter (fun pr => (shiftMask st.1 pr.1.1 pr.1.2).testBit idx)).length := by
          rw [← hmap1, List.filter_map, List.length_map]; rfl
        have heq2 : (boxPairs.filter (fun pr => (shiftMask st.1 pr.1.1 pr.1.2).testBit idx)) =
            boxPairs.filter (fun pr => B ((x, y) + pr.2)) := by
          apply List.filter_congr
          intro pr hpr
          exact shiftMask_eq_B hm.2.1 hinx.1 hinx.2 hiny.1 hiny.2 hpr
        have heq3 : (boxPairs.filter (fun pr => B ((x, y) + pr.2))).length =
            (boxOffsets.filter (fun d => B ((x, y) + d))).length := by
          rw [← hmap2, List.filter_map, List.length_map]; rfl
        have hperm : boxOffsets.Perm knightList := by decide
        rw [heq1, heq2, heq3, (hperm.filter _).length_eq]
        rfl
      rw [hcnt] at hfc
      by_cases h56 : inD 56 (x, y)
      · rw [testBit_birth_expr, hfc.1, hfc.2, hm.2.2 (x, y) h56]
        unfold stepB
        set c := hitCount B (x, y)
        cases H (x, y)
        · by_cases h1 : c = 1
          · rw [h1]; decide
          · by_cases h0 : c = 0
            · rw [h0]; decide
            · have hge1 : 1 ≤ c := by omega
              have hge2 : 2 ≤ c := by omega
              simp [h1, hge1, hge2]
        · simp
      · have hc0 : hitCount B (x, y) = 0 := by
          by_contra hne
          have hpos : 0 < (knightList.filter (fun d => B ((x, y) + d))).length := by
            unfold hitCount at hne; omega
          obtain ⟨d, hd⟩ := List.exists_mem_of_length_pos hpos
          rw [List.mem_filter] at hd
          have hq := inD_step (hD _ hd.2) (knightList_neg hd.1)
          have heq : (x, y) + d + (-d) = (x, y) := by abel
          rw [heq] at hq
          apply h56
          obtain ⟨a, b, c⟩ := hq
          refine ⟨by omega, by omega, by omega⟩
        rw [hc0] at hfc
        rw [testBit_birth_expr, hfc.1]
        unfold stepB; rw [hc0]; simp
  · intro p hp56
    rcases p with ⟨x, y⟩
    have ⟨hx56, hy56, _⟩ := hp56
    dsimp only at hx56 hy56
    rw [abs_le] at hx56 hy56
    set idx := boxIdx (x, y)
    have hinx : -114 ≤ x ∧ x ≤ 114 := by omega
    have hiny : -114 ≤ y ∧ y ≤ 114 := by omega
    unfold stepBox
    dsimp only
    have hfc := foldl_box_count_testBit st.1 idx boxShifts 0 0
    dsimp only at hfc
    rw [Nat.zero_testBit, Bool.false_or, Bool.false_and, Bool.false_or] at hfc
    have hcnt : (boxShifts.filter (fun s => (shiftMask st.1 s.1 s.2).testBit idx)).length =
        hitCount B (x, y) := by
      have hmap1 : boxPairs.map Prod.fst = boxShifts := rfl
      have hmap2 : boxPairs.map Prod.snd = boxOffsets := rfl
      have heq1 : (boxShifts.filter (fun s => (shiftMask st.1 s.1 s.2).testBit idx)).length =
          (boxPairs.filter (fun pr => (shiftMask st.1 pr.1.1 pr.1.2).testBit idx)).length := by
        rw [← hmap1, List.filter_map, List.length_map]; rfl
      have heq2 : (boxPairs.filter (fun pr => (shiftMask st.1 pr.1.1 pr.1.2).testBit idx)) =
          boxPairs.filter (fun pr => B ((x, y) + pr.2)) := by
        apply List.filter_congr
        intro pr hpr
        exact shiftMask_eq_B hm.2.1 hinx.1 hinx.2 hiny.1 hiny.2 hpr
      have heq3 : (boxPairs.filter (fun pr => B ((x, y) + pr.2))).length =
          (boxOffsets.filter (fun d => B ((x, y) + d))).length := by
        rw [← hmap2, List.filter_map, List.length_map]; rfl
      have hperm : boxOffsets.Perm knightList := by decide
      rw [heq1, heq2, heq3, (hperm.filter _).length_eq]
      rfl
    have hany : decide (1 ≤ hitCount B (x, y)) = knightList.any (fun d => B ((x, y) + d)) := by
      unfold hitCount
      by_cases h : knightList.any (fun d => B ((x, y) + d)) = true
      · rw [h]
        rw [List.any_eq_true] at h
        obtain ⟨d, hd, hbd⟩ := h
        have hpos : 0 < (knightList.filter (fun d => B ((x, y) + d))).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hd, hbd⟩)
        exact decide_eq_true (by omega)
      · have hf : knightList.any (fun d => B ((x, y) + d)) = false := by
          cases hv : knightList.any (fun d => B ((x, y) + d)) <;> simp_all
        rw [hf]
        have hempty : knightList.filter (fun d => B ((x, y) + d)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro d hd hbd
          have : knightList.any (fun d => B ((x, y) + d)) = true := List.any_eq_true.mpr ⟨d, hd, hbd⟩
          rw [hf] at this; exact Bool.noConfusion this
        rw [hempty]; decide
    rw [Nat.testBit_or, hm.2.2 (x, y) hp56, hfc.1, hcnt, hany]
    rfl

lemma originBoxBit_testBit (i : ℕ) :
    originBoxBit.testBit i = decide (i = 116 * boxPitch + 116) := by
  unfold originBoxBit
  rw [Nat.testBit_shiftLeft, testBit_one_eq_decide]
  by_cases h : i = 116 * boxPitch + 116
  · subst h; simp
  · by_cases hle : 116 * boxPitch + 116 ≤ i
    · have hne : i - (116 * boxPitch + 116) ≠ 0 := by omega
      simp [hle, h, hne]
    · simp [hle, h]

lemma baseBox_matches : ∀ t ≤ 56, BoxMatches (baseBH t).1 (baseBH t).2 (iterBox t baseBox0) := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hne : i ≠ 116 * boxPitch + 116 := by
        rintro rfl
        have : boxMask.testBit (116 * boxPitch + 116) = true := by
          have := boxMask_testBit_of_bounds (x := 0) (y := 0) (by decide) (by decide) (by decide) (by decide)
          simpa [boxIdx, boxOff] using this
        rw [this] at hi; exact Bool.noConfusion hi
      simp [iterBox, baseBox0, originBoxBit_testBit, hne]
    · intro x y hx1 hx2 hy1 hy2
      simp only [iterBox, baseBox0, baseBH, evolve, originB, originBoxBit_testBit]
      unfold boxIdx boxOff boxPitch
      by_cases h0 : (x, y) = (0, 0)
      · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; decide
      · have hne : (y + 116).toNat * 236 + (x + 116).toNat ≠ 116 * 236 + 116 := by
          intro heq
          have : x = 0 ∧ y = 0 := by omega
          exact h0 (Prod.ext this.1 this.2)
        simp [h0, hne]
    · intro p hp
      simp only [iterBox, baseBox0, baseBH, evolve, originB, originBoxBit_testBit]
      rcases p with ⟨x, y⟩
      obtain ⟨h1, h2, _⟩ := hp
      dsimp only at h1 h2
      rw [abs_le] at h1 h2
      unfold boxIdx boxOff boxPitch
      by_cases h0 : (x, y) = (0, 0)
      · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; decide
      · have hne : (y + 116).toNat * 236 + (x + 116).toNat ≠ 116 * 236 + 116 := by
          intro heq
          have : x = 0 ∧ y = 0 := by omega
          exact h0 (Prod.ext this.1 this.2)
        simp [h0, hne]
  | succ t ih =>
    have hiter : iterBox (t + 1) baseBox0 = stepBox (iterBox t baseBox0) := by
      have := iterBox_add t 1 baseBox0
      simpa [iterBox] using this
    rw [hiter]
    exact stepBox_sound (by omega) (baseB_inD t) (ih (by omega))

lemma buildWallBox_testBit (idx : ℕ) :
    buildWallBox.testBit idx =
      (List.range 113).any (fun a =>
        (List.range (min 169 (117 + a))).any (fun b =>
          wall56State.2.testBit (a * 176 + b) &&
          decide (idx = (116 + a - b) * boxPitch + (116 - a)))) := by
  unfold buildWallBox
  set w := wall56State.2
  have hinner : ∀ (a : ℕ) (ls : List ℕ) (init : ℕ),
      (ls.foldl (fun acc2 b =>
        if (w >>> (a * 176)).testBit b then
          acc2 ||| (1 <<< ((116 + a - b) * boxPitch + (116 - a)))
        else acc2) init).testBit idx =
      (init.testBit idx || ls.any (fun b =>
        w.testBit (a * 176 + b) &&
        decide (idx = (116 + a - b) * boxPitch + (116 - a)))) := by
    intro a ls
    induction ls with
    | nil => intro init; simp
    | cons b rest ih =>
      intro init
      simp only [List.foldl_cons, List.any_cons]
      rw [ih]
      have hsh : (w >>> (a * 176)).testBit b = w.testBit (a * 176 + b) := by
        rw [Nat.testBit_shiftRight]
      rw [hsh]
      cases hw : w.testBit (a * 176 + b) with
      | false => simp
      | true =>
        simp only [↓reduceIte, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_one_eq_decide]
        have hbit : (decide ((116 + a - b) * boxPitch + (116 - a) ≤ idx) &&
            decide (idx - ((116 + a - b) * boxPitch + (116 - a)) = 0)) =
            decide (idx = (116 + a - b) * boxPitch + (116 - a)) := by
          by_cases he : idx = (116 + a - b) * boxPitch + (116 - a)
          · subst he; simp
          · by_cases hle : (116 + a - b) * boxPitch + (116 - a) ≤ idx
            · have : idx - ((116 + a - b) * boxPitch + (116 - a)) ≠ 0 := by omega
              simp [he, hle, this]
            · simp [he, hle]
        rw [hbit, Bool.or_assoc]
  have houter : ∀ (la : List ℕ) (init : ℕ),
      (la.foldl (fun acc a =>
        let row := w >>> (a * 176)
        let bLim := min 169 (117 + a)
        (List.range bLim).foldl (fun acc2 b =>
          if row.testBit b then
            acc2 ||| (1 <<< ((116 + a - b) * boxPitch + (116 - a)))
          else acc2) acc) init).testBit idx =
      (init.testBit idx || la.any (fun a =>
        (List.range (min 169 (117 + a))).any (fun b =>
          w.testBit (a * 176 + b) &&
          decide (idx = (116 + a - b) * boxPitch + (116 - a))))) := by
    intro la
    induction la with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons, List.any_cons]
      rw [ih, hinner, Bool.or_assoc]
  rw [houter, Nat.zero_testBit, Bool.false_or]

lemma copyBox_matches {k : ℕ} (hk : 8 ≤ k) :
    ∀ t ≤ 56, BoxMatches (copyBH (2 ^ k) t).1 (copyBH (2 ^ k) t).2 (iterBox t copyBox0) := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      constructor
      · have hne : i ≠ 116 * boxPitch + 116 := by
          rintro rfl
          have : boxMask.testBit (116 * boxPitch + 116) = true := by
            have := boxMask_testBit_of_bounds (x := 0) (y := 0) (by decide) (by decide) (by decide) (by decide)
            simpa [boxIdx, boxOff] using this
          rw [this] at hi; exact Bool.noConfusion hi
        simp [iterBox, copyBox0, originBoxBit_testBit, hne]
      · simp only [iterBox, copyBox0]
        rw [buildWallBox_testBit, Bool.eq_false_iff]
        intro h
        rw [List.any_eq_true] at h
        rcases h with ⟨a, ha, hb⟩
        rw [List.mem_range] at ha
        rw [List.any_eq_true] at hb
        rcases hb with ⟨b, hb, hcond⟩
        rw [List.mem_range] at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hm : boxMask.testBit ((116 + a - b) * boxPitch + (116 - a)) = true := by
          rw [boxMask_testBit (by unfold boxPitch; omega)]
          exact decide_eq_true ⟨by unfold boxMax; omega, by unfold boxMax; omega⟩
        rw [← hcond.2] at hm
        rw [hm] at hi; exact Bool.noConfusion hi
    · intro x y hx1 hx2 hy1 hy2
      simp only [iterBox, copyBox0, copyBH, evolve, originB, originBoxBit_testBit]
      unfold boxIdx boxOff boxPitch
      by_cases h0 : (x, y) = (0, 0)
      · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; decide
      · have hne : (y + 116).toNat * 236 + (x + 116).toNat ≠ 116 * 236 + 116 := by
          intro heq
          have : x = 0 ∧ y = 0 := by omega
          exact h0 (Prod.ext this.1 this.2)
        simp [h0, hne]
    · intro p hp
      rcases p with ⟨x, y⟩
      obtain ⟨hx56, hy56, hxy56⟩ := hp
      dsimp only at hx56 hy56 hxy56
      rw [abs_le] at hx56 hy56
      have hnx := neg_le_abs x
      have hny := neg_le_abs y
      simp only [iterBox, copyBox0, copyBH, evolve]
      rw [buildWallBox_testBit]
      by_cases hquad : x ≤ 0 ∧ x + y ≤ 0
      · set a := (-x).toNat
        set b := (-(x + y)).toNat
        have ha : a ≤ 112 := by omega
        have hb : b ≤ 168 := by omega
        have hblim : b < min 169 (117 + a) := by omega
        have hold := old_corner_eq hk a b ha hb
        have hpt : (2 * (2 : ℤ) ^ k - (a : ℤ), (2 : ℤ) ^ k + (a : ℤ) - (b : ℤ)) =
            (x, y) + (2 * ((2 ^ k : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ)) := by
          apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> omega
        rw [hpt] at hold
        rw [hold]
        have hidx : boxIdx (x, y) = (116 + a - b) * boxPitch + (116 - a) := by
          unfold boxIdx boxOff boxPitch; omega
        cases hw : wall56State.2.testBit (a * 176 + b) with
        | true =>
          rw [List.any_eq_true]
          refine ⟨a, List.mem_range.mpr (by omega), List.any_eq_true.mpr ⟨b, List.mem_range.mpr hblim, ?_⟩⟩
          simp [hw, hidx]
        | false =>
          rw [Bool.eq_false_iff]
          intro h
          rw [List.any_eq_true] at h
          rcases h with ⟨a', ha', h2⟩
          rw [List.mem_range] at ha'
          rw [List.any_eq_true] at h2
          rcases h2 with ⟨b', hb', hcond⟩
          rw [List.mem_range] at hb'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rw [hidx] at hcond
          unfold boxPitch at hcond
          have heqa : a' = a := by omega
          have heqb : b' = b := by omega
          subst a'; subst b'
          rw [hw] at hcond; exact Bool.noConfusion hcond.1
      · have hbf : (baseBH (2 ^ k)).2 ((x, y) + (2 * ((2 ^ k : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ))) = false := by
          cases hv : (baseBH (2 ^ k)).2 ((x, y) + (2 * ((2 ^ k : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ))) with
          | false => rfl
          | true =>
            exfalso
            have hbd := baseH_inD (2 ^ k) _ hv
            simp only [inD, Prod.fst_add, Prod.snd_add] at hbd
            have h1 : x + 2 * ((2 ^ k : ℕ) : ℤ) ≤ 2 * ((2 ^ k : ℕ) : ℤ) := le_trans (le_abs_self _) hbd.1
            have h2 : (x + 2 * ((2 ^ k : ℕ) : ℤ)) + (y + ((2 ^ k : ℕ) : ℤ)) ≤ 3 * ((2 ^ k : ℕ) : ℤ) :=
              le_trans (add_le_add (le_abs_self _) (le_abs_self _)) hbd.2.2
            omega
        rw [hbf, Bool.eq_false_iff]
        intro h
        rw [List.any_eq_true] at h
        rcases h with ⟨a', ha', h2⟩
        rw [List.mem_range] at ha'
        rw [List.any_eq_true] at h2
        rcases h2 with ⟨b', hb', hcond⟩
        rw [List.mem_range] at hb'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        unfold boxIdx boxOff boxPitch at hcond
        have hxle : x ≤ 0 := by omega
        have hxyle : x + y ≤ 0 := by omega
        exact hquad ⟨hxle, hxyle⟩
  | succ t ih =>
    have hiter : iterBox (t + 1) copyBox0 = stepBox (iterBox t copyBox0) := by
      have := iterBox_add t 1 copyBox0
      simpa [iterBox] using this
    rw [hiter]
    exact stepBox_sound (by omega) (copyB_inD (2 ^ k) t) (ih (by omega))

/-! ### Straight-edge CornerSpec (`start = 48`, `A = 20`, `C = 26`, `period = 32`) -/

def isBadHole (p : Cell) : Bool :=
  decide (p = (-4, 9) ∨ p = (-1, 4) ∨ p = (0, 7))

def isBadHoleNat (ix iy : ℕ) : Bool :=
  (ix == 112 && iy == 125) || (ix == 115 && iy == 120) || (ix == 116 && iy == 123)

def specHP (s : ℤ) (hs : s = 1 ∨ s = -1) : CornerSpec where
  A := 20
  B := 26
  pitch := 34
  v1 := 2
  v2 := 3
  proj := fun p => (-s * p.2, s * (p.1 - p.2))
  unproj := fun u => (s * (u.2 - u.1), -s * u.1)
  hBp := by decide
  hv1 := by decide
  hv2 := by decide
  hproj_add := fun p q => by apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  hproj_inv := fun p => by rcases hs with rfl | rfl <;> apply Prod.ext <;> dsimp only <;> ring
  hunproj_inv := fun u => by rcases hs with rfl | rfl <;> apply Prod.ext <;> dsimp only <;> ring
  hmoves := by
    intro d hd
    simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hs with rfl | rfl <;>
      (rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

def specHPPos : CornerSpec := specHP 1 (Or.inl rfl)
def specHPNeg : CornerSpec := specHP (-1) (Or.inr rfl)

/-- Pure-Nat packing from box at `t = 48` into `Corner(20, 26)`!
    For `isPos = true` (`s = 1`): `ix = 164 + a - b`, `iy = 20 + a`.
    For `isPos = false` (`s = -1`): `ix = 68 + b - a`, `iy = 212 - a`. -/
def packHPFromBoxNat (isPos : Bool) (st : ℕ × ℕ) : ℕ × ℕ :=
  let pack1 (bits : ℕ) : ℕ :=
    (List.range 21).foldl (fun acc a =>
      let iy := if isPos then 20 + a else 212 - a
      let row := bits >>> (iy * boxPitch)
      (List.range 27).foldl (fun acc2 b =>
        let ix := if isPos then 164 + a - b else 68 + b - a
        if row.testBit ix then
          acc2 ||| (1 <<< (a * 34 + b))
        else acc2) acc) 0
  (pack1 st.1, pack1 st.2)

lemma packHP_bit (isPos : Bool) (bits : ℕ) (idx : ℕ) :
    ((List.range 21).foldl (fun acc a =>
      let iy := if isPos then 20 + a else 212 - a
      let row := bits >>> (iy * boxPitch)
      (List.range 27).foldl (fun acc2 b =>
        let ix := if isPos then 164 + a - b else 68 + b - a
        if row.testBit ix then
          acc2 ||| (1 <<< (a * 34 + b))
        else acc2) acc) 0).testBit idx =
    (List.range 21).any (fun a =>
      (List.range 27).any (fun b =>
        let iy := if isPos then 20 + a else 212 - a
        let ix := if isPos then 164 + a - b else 68 + b - a
        bits.testBit (iy * boxPitch + ix) &&
        decide (idx = a * 34 + b))) := by
  have hinner : ∀ (a : ℕ) (ls : List ℕ) (init : ℕ),
      (ls.foldl (fun acc2 b =>
        let iy := if isPos then 20 + a else 212 - a
        let ix := if isPos then 164 + a - b else 68 + b - a
        if (bits >>> (iy * boxPitch)).testBit ix then
          acc2 ||| (1 <<< (a * 34 + b))
        else acc2) init).testBit idx =
      (init.testBit idx || ls.any (fun b =>
        let iy := if isPos then 20 + a else 212 - a
        let ix := if isPos then 164 + a - b else 68 + b - a
        bits.testBit (iy * boxPitch + ix) &&
        decide (idx = a * 34 + b))) := by
    intro a ls
    induction ls with
    | nil => intro init; simp
    | cons b rest ih =>
      intro init
      simp only [List.foldl_cons, List.any_cons]
      rw [ih]
      set iy := if isPos then 20 + a else 212 - a
      set ix := if isPos then 164 + a - b else 68 + b - a
      have hsh : (bits >>> (iy * boxPitch)).testBit ix = bits.testBit (iy * boxPitch + ix) := by
        rw [Nat.testBit_shiftRight]
      rw [hsh]
      cases hv : bits.testBit (iy * boxPitch + ix) with
      | false => simp
      | true =>
        simp only [↓reduceIte, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_one_eq_decide]
        have hbit : (decide (a * 34 + b ≤ idx) && decide (idx - (a * 34 + b) = 0)) =
            decide (idx = a * 34 + b) := by
          by_cases he : idx = a * 34 + b
          · subst he; simp
          · by_cases hle : a * 34 + b ≤ idx
            · have : idx - (a * 34 + b) ≠ 0 := by omega
              simp [he, hle, this]
            · simp [he, hle]
        rw [hbit, Bool.or_assoc]
  have houter : ∀ (la : List ℕ) (init : ℕ),
      (la.foldl (fun acc a =>
        let iy := if isPos then 20 + a else 212 - a
        let row := bits >>> (iy * boxPitch)
        (List.range 27).foldl (fun acc2 b =>
          let ix := if isPos then 164 + a - b else 68 + b - a
          if row.testBit ix then
            acc2 ||| (1 <<< (a * 34 + b))
          else acc2) acc) init).testBit idx =
      (init.testBit idx || la.any (fun a =>
        (List.range 27).any (fun b =>
          let iy := if isPos then 20 + a else 212 - a
          let ix := if isPos then 164 + a - b else 68 + b - a
          bits.testBit (iy * boxPitch + ix) &&
          decide (idx = a * 34 + b)))) := by
    intro la
    induction la with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons, List.any_cons]
      rw [ih, hinner, Bool.or_assoc]
  rw [houter, Nat.zero_testBit, Bool.false_or]

lemma packHP_matches (isPos : Bool) {B H : Cell → Bool} {st : ℕ × ℕ}
    (hm : BoxMatches B H st) :
    let s : ℤ := if isPos then 1 else -1
    let hs : s = 1 ∨ s = -1 := by cases isPos <;> simp [s]
    (specHP s hs).Matches 48 B H (packHPFromBoxNat isPos st) := by
  intro s hs
  have hcell : ∀ a b : ℕ, a ≤ 20 → b ≤ 26 →
      (specHP s hs).cellAt 48 a b = (s * ((48 : ℤ) + (a : ℤ) - (b : ℤ)), s * ((a : ℤ) - 96)) ∧
      boxIdx ((specHP s hs).cellAt 48 a b) =
        (if isPos then 20 + a else 212 - a) * boxPitch + (if isPos then 164 + a - b else 68 + b - a) := by
    intro a b ha hb
    have h1 : (specHP s hs).cellAt 48 a b = (s * ((48 : ℤ) + (a : ℤ) - (b : ℤ)), s * ((a : ℤ) - 96)) := by
      unfold CornerSpec.cellAt specHP
      cases isPos <;> (dsimp only [s]; apply Prod.ext <;> dsimp only <;> ring)
    refine ⟨h1, ?_⟩
    rw [h1]
    unfold boxIdx boxOff boxPitch
    cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true]; omega)
  have hpack_clean : ∀ bits i, (specHP s hs).mask.testBit i = false →
      ((List.range 21).foldl (fun acc a =>
        let iy := if isPos then 20 + a else 212 - a
        let row := bits >>> (iy * boxPitch)
        (List.range 27).foldl (fun acc2 b =>
          let ix := if isPos then 164 + a - b else 68 + b - a
          if row.testBit ix then
            acc2 ||| (1 <<< (a * 34 + b))
          else acc2) acc) 0).testBit i = false := by
    intro bits i hi
    rw [packHP_bit, Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    rcases h with ⟨a, ha, h2⟩
    rw [List.mem_range] at ha
    rw [List.any_eq_true] at h2
    rcases h2 with ⟨b, hb, hcond⟩
    rw [List.mem_range] at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hmt : (specHP s hs).mask.testBit i = true := by
      rw [hcond.2]
      unfold CornerSpec.mask
      dsimp only [specHP]
      rw [mkMask_testBit (by decide) (by omega)]
      exact decide_eq_true ⟨by omega, by omega⟩
    rw [hmt] at hi; exact Bool.noConfusion hi
  have hpack_val : ∀ bits (a b : ℕ), a ≤ 20 → b ≤ 26 →
      ((List.range 21).foldl (fun acc a' =>
        let iy := if isPos then 20 + a' else 212 - a'
        let row := bits >>> (iy * boxPitch)
        (List.range 27).foldl (fun acc2 b' =>
          let ix := if isPos then 164 + a' - b' else 68 + b' - a'
          if row.testBit ix then
            acc2 ||| (1 <<< (a' * 34 + b'))
          else acc2) acc) 0).testBit (a * 34 + b) =
      bits.testBit ((if isPos then 20 + a else 212 - a) * boxPitch +
        (if isPos then 164 + a - b else 68 + b - a)) := by
    intro bits a b ha hb
    rw [packHP_bit]
    cases hv : bits.testBit ((if isPos then 20 + a else 212 - a) * boxPitch +
        (if isPos then 164 + a - b else 68 + b - a)) with
    | true =>
      rw [List.any_eq_true]
      refine ⟨a, List.mem_range.mpr (by omega), List.any_eq_true.mpr ⟨b, List.mem_range.mpr (by omega), ?_⟩⟩
      simp only [hv, Bool.true_and, decide_true]
    | false =>
      rw [Bool.eq_false_iff]
      intro h
      rw [List.any_eq_true] at h
      rcases h with ⟨a', ha', h2⟩
      rw [List.mem_range] at ha'
      rw [List.any_eq_true] at h2
      rcases h2 with ⟨b', hb', hcond⟩
      rw [List.mem_range] at hb'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have heqa : a' = a := by omega
      have heqb : b' = b := by omega
      subst a'; subst b'
      rw [hv] at hcond; exact Bool.noConfusion hcond.1
  constructor
  · intro i hi
    exact ⟨hpack_clean st.1 i hi, hpack_clean st.2 i hi⟩
  · intro a b ha hb
    have ha20 : a ≤ 20 := ha
    have hb26 : b ≤ 26 := hb
    obtain ⟨hc1, hc2⟩ := hcell a b ha20 hb26
    have hin56 : inD 56 ((specHP s hs).cellAt 48 a b) := by
      rw [hc1]
      cases isPos with
      | true =>
        simp only [s, ↓reduceIte, inD]
        have h1 : |(1 : ℤ) * (48 + (a : ℤ) - (b : ℤ))| ≤ 68 := by rw [abs_le]; omega
        have h2 : |(1 : ℤ) * ((a : ℤ) - 96)| ≤ 96 := by rw [abs_le]; omega
        exact ⟨by omega, by omega, by omega⟩
      | false =>
        simp only [s, Bool.false_eq_true, ↓reduceIte, inD]
        have h1 : |(-1 : ℤ) * (48 + (a : ℤ) - (b : ℤ))| ≤ 68 := by rw [abs_le]; omega
        have h2 : |(-1 : ℤ) * ((a : ℤ) - 96)| ≤ 96 := by rw [abs_le]; omega
        exact ⟨by omega, by omega, by omega⟩
    have hbox : -116 ≤ ((specHP s hs).cellAt 48 a b).1 ∧ ((specHP s hs).cellAt 48 a b).1 ≤ 116 ∧
        -116 ≤ ((specHP s hs).cellAt 48 a b).2 ∧ ((specHP s hs).cellAt 48 a b).2 ≤ 116 := by
      obtain ⟨h1, h2, _⟩ := hin56
      rw [abs_le] at h1 h2
      omega
    constructor
    · dsimp only [packHPFromBoxNat, specHP]
      rw [hpack_val st.1 a b ha20 hb26, ← hc2]
      have h1 := hm.2.1 ((specHP s hs).cellAt 48 a b).1 ((specHP s hs).cellAt 48 a b).2
        hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2
      rwa [Prod.mk.eta] at h1
    · dsimp only [packHPFromBoxNat, specHP]
      rw [hpack_val st.2 a b ha20 hb26, ← hc2]
      exact hm.2.2 _ hin56

lemma hp_matches_ge48 (isPos : Bool) {k : ℕ} (hk : 8 ≤ k) (isCopy : Bool) :
    ∀ t ≥ 48,
      let s : ℤ := if isPos then 1 else -1
      let hs : s = 1 ∨ s = -1 := by cases isPos <;> simp [s]
      let S := specHP s hs
      let st48 := packHPFromBoxNat isPos (iterBox 48 (if isCopy then copyBox0 else baseBox0))
      let BH := if isCopy then copyBH (2 ^ k) else baseBH
      S.Matches t (BH t).1 (BH t).2 (iterCorner S.mask S.own S.moves (t - 48) st48) := by
  intro t ht s hs
  obtain ⟨r, rfl⟩ : ∃ r, t = 48 + r := ⟨t - 48, by omega⟩
  clear ht
  simp only [Nat.add_sub_cancel_left]
  induction r with
  | zero =>
    simp only [Nat.add_zero, iterCorner]
    cases isCopy with
    | false => exact packHP_matches isPos (baseBox_matches 48 (by decide))
    | true => exact packHP_matches isPos (copyBox_matches hk 48 (by decide))
  | succ r ih =>
    have hiter : iterCorner (specHP s hs).mask (specHP s hs).own (specHP s hs).moves (r + 1)
        (packHPFromBoxNat isPos (iterBox 48 (if isCopy then copyBox0 else baseBox0))) =
      stepCorner (specHP s hs).mask (specHP s hs).own (specHP s hs).moves
        (iterCorner (specHP s hs).mask (specHP s hs).own (specHP s hs).moves r
          (packHPFromBoxNat isPos (iterBox 48 (if isCopy then copyBox0 else baseBox0)))) := by
      have := iterCorner_add (specHP s hs).mask (specHP s hs).own (specHP s hs).moves r 1
        (packHPFromBoxNat isPos (iterBox 48 (if isCopy then copyBox0 else baseBox0)))
      simpa [iterCorner] using this
    rw [hiter, ← Nat.add_assoc]
    have hstep_eq : ((if isCopy then copyBH (2 ^ k) else baseBH) (48 + r + 1)) =
        (stepB ((if isCopy then copyBH (2 ^ k) else baseBH) (48 + r)).1
               ((if isCopy then copyBH (2 ^ k) else baseBH) (48 + r)).2,
         stepH ((if isCopy then copyBH (2 ^ k) else baseBH) (48 + r)).1
               ((if isCopy then copyBH (2 ^ k) else baseBH) (48 + r)).2) := by
      cases isCopy <;> rfl
    rw [hstep_eq]
    dsimp only
    apply (specHP s hs).step_sound ih
    · intro a b ha hb d hd hlt
      set BH := if isCopy then copyBH (2 ^ k) else baseBH
      cases hv : (BH (48 + r)).1 ((specHP s hs).cellAt (48 + r + 1) a b + (-d)) with
      | false => rfl
      | true =>
        exfalso
        have hbd : inD (48 + r) ((specHP s hs).cellAt (48 + r + 1) a b + (-d)) := by
          cases isCopy with
          | false => exact baseB_inD (48 + r) _ hv
          | true => exact copyB_inD (2 ^ k) (48 + r) _ hv
        have hdm := (specHP s hs).hmoves d hd
        have h1 := hbd.1; have h2 := hbd.2.1; have h3 := hbd.2.2
        have hxa := le_abs_self ((specHP s hs).cellAt (48 + r + 1) a b + (-d)).1
        have hxb := neg_le_abs ((specHP s hs).cellAt (48 + r + 1) a b + (-d)).1
        have hya := le_abs_self ((specHP s hs).cellAt (48 + r + 1) a b + (-d)).2
        have hyb := neg_le_abs ((specHP s hs).cellAt (48 + r + 1) a b + (-d)).2
        rw [abs_le] at h1 h2
        unfold CornerSpec.cellAt at h1 h2 h3 hxa hxb hya hyb
        unfold specHP at h1 h2 h3 hxa hxb hya hyb hlt hdm
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at h1 h2 h3 hxa hxb hya hyb
        cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at h1 h2 h3 hxa hxb hya hyb hlt hdm; push_cast at h1 h2 h3 hxa hxb hya hyb; omega)
    · intro a b ha hb hlt
      set BH := if isCopy then copyBH (2 ^ k) else baseBH
      cases hv : (BH (48 + r)).2 ((specHP s hs).cellAt (48 + r + 1) a b) with
      | false => rfl
      | true =>
        exfalso
        set p := (specHP s hs).cellAt (48 + r + 1) a b
        have hp_inD : inD (48 + r) p := by
          cases isCopy with
          | false => exact baseH_inD (48 + r) p hv
          | true =>
            have hp_not_old : (copyBH (2 ^ k) 0).2 p = false := by
              cases h0 : (copyBH (2 ^ k) 0).2 p with
              | false => rfl
              | true =>
                exfalso
                simp only [copyBH, evolve] at h0
                have hbd := baseH_inD (2 ^ k) _ h0
                simp only [inD, Prod.fst_add, Prod.snd_add] at hbd
                have h1 : p.1 ≤ 0 := by have := le_trans (le_abs_self _) hbd.1; omega
                have h2 : p.1 + p.2 ≤ 0 := by
                  have := le_trans (add_le_add (le_abs_self _) (le_abs_self _)) hbd.2.2; omega
                have ha20 : a ≤ 20 := ha
                have hb26 : b ≤ 26 := hb
                unfold p CornerSpec.cellAt specHP at h1 h2
                cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at h1 h2; push_cast at h1 h2; omega)
            have hrec : ∀ m : ℕ, (copyBH (2 ^ k) m).2 p = true →
                (copyBH (2 ^ k) 0).2 p = true ∨
                ∃ u < m, ∃ d ∈ knightList, (copyBH (2 ^ k) u).1 (p + d) = true := by
              intro m hm'
              induction m with
              | zero => exact Or.inl hm'
              | succ m ih' =>
                simp only [copyBH, evolve, stepH, Bool.or_eq_true, List.any_eq_true] at hm'
                rcases hm' with hold | ⟨d, hd, hpd⟩
                · rcases ih' hold with h0 | ⟨u, hu, d, hd, hb'⟩
                  · exact Or.inl h0
                  · exact Or.inr ⟨u, by omega, d, hd, hb'⟩
                · exact Or.inr ⟨m, Nat.lt_succ_self m, d, hd, hpd⟩
            rcases hrec (48 + r) hv with h0 | ⟨u, hu, d, hd, hb'⟩
            · rw [hp_not_old] at h0; exact Bool.noConfusion h0
            · have hstep := inD_step (copyB_inD (2 ^ k) u (p + d) hb') (knightList_neg hd)
              have heq : (p + d) + (-d) = p := by abel
              rw [heq] at hstep
              exact ⟨by have := hstep.1; omega, by have := hstep.2.1; omega, by have := hstep.2.2; omega⟩
        have h2 := hp_inD.2.1; have h3 := hp_inD.2.2
        have hxa := le_abs_self p.1; have hxb := neg_le_abs p.1
        have hya := le_abs_self p.2; have hyb := neg_le_abs p.2
        rw [abs_le] at h2
        unfold p CornerSpec.cellAt specHP at h2 h3 hxa hxb hya hyb
        dsimp only [specHP] at hlt
        cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at h2 h3 hxa hxb hya hyb; push_cast at h2 h3 hxa hxb hya hyb; omega)

/-! ### Single-pass pure-Nat `checkBoxAll`: runs `traceBox 56` ONCE for `initial` + `half_plane`! -/

/-- Shifted knight offsets `(dx+2, dy+2) ∈ [0..4] × [0..4]`. -/
def knightNat : List (ℕ × ℕ) :=
  [(4, 3), (3, 4), (1, 4), (0, 3), (0, 1), (1, 0), (3, 0), (4, 1)]

def checkBoxAll : Bool :=
  let bTr := traceBox 56 baseBox0
  let cTr := traceBox 56 copyBox0
  -- 1. Initial check at t = 16 (on ix, iy in [84..148], i.e. x, y in [-32..32])
  let b16 := bTr.getD 16 (0, 0)
  let c16 := cTr.getD 16 (0, 0)
  let okInitGrid := (List.range 65).all fun rx =>
    let ix := 84 + rx
    (List.range 65).all fun ry =>
      let iy := 84 + ry
      -- 2*x + y >= 0 <-> 2*ix + iy >= 348
      if 2 * ix + iy < 348 then true else
      let idx := iy * boxPitch + ix
      (b16.1.testBit idx == c16.1.testBit idx) &&
      (isBadHoleNat ix iy || (b16.2.testBit idx == c16.2.testBit idx))
  let okInitHoles := ([(112, 125), (115, 120), (116, 123)] : List (ℕ × ℕ)).all fun pr =>
    knightNat.all fun d =>
      let idx := (pr.2 + d.2 - 2) * boxPitch + (pr.1 + d.1 - 2)
      !b16.1.testBit idx && !c16.1.testBit idx && b16.2.testBit idx && c16.2.testBit idx
  -- 2. Half-plane check (s = +1 and s = -1)
  let b48 := bTr.getD 48 (0, 0)
  let c48 := cTr.getD 48 (0, 0)
  let checkDir (isPos : Bool) (S : CornerSpec) : Bool :=
    let bHP0 := packHPFromBoxNat isPos b48
    let cHP0 := packHPFromBoxNat isPos c48
    let bCyc := traceCorner S.mask S.own S.moves 32 bHP0
    let cCyc := traceCorner S.mask S.own S.moves 32 cHP0
    let cycOk := (bCyc.getD 32 (0, 0) == bHP0) && (cCyc.getD 32 (0, 0) == cHP0)
    -- Small n in [0..50]
    let smallOk := (List.range 51).all fun n =>
      (List.range 5).all fun off =>
        let ix := if isPos then 116 + n else 116 - n
        let iy := if isPos then 116 + off - 2 * n else 116 + 2 * n + off
        if isBadHoleNat ix iy then true else
        knightNat.all fun d =>
          -- 2*q.1 + q.2 = off + 2*(d.1-2) + (d.2-2) = off + 2*d.1 + d.2 - 6 < 0 <-> off + 2*d.1 + d.2 < 6
          if 6 ≤ off + 2 * d.1 + d.2 then true else
          let qx := ix + d.1 - 2
          let qy := iy + d.2 - 2
          let ip := iy * boxPitch + ix
          let iq := qy * boxPitch + qx
          let tStart := max 16 (n - 3)
          let tEnd := max 16 (n + 6)
          let okRange := (List.range (tEnd + 1 - tStart)).all fun du =>
            let t := tStart + du
            let bt := bTr.getD t (0, 0)
            let ct := cTr.getD t (0, 0)
            (bt.2.testBit ip && ct.2.testBit ip) || (bt.1.testBit iq == ct.1.testBit iq)
          let bEnd := bTr.getD tEnd (0, 0)
          let cEnd := cTr.getD tEnd (0, 0)
          let okEnd := (bEnd.2.testBit ip && cEnd.2.testBit ip) || (bEnd.2.testBit iq && cEnd.2.testBit iq)
          okRange && okEnd
    -- Large n >= 51: rem = n % 32, du in [0..9] (u = du - 3)
    -- Pure Nat:
    --   if isPos (s=1):
    --     a_p = 2*du + off - 6  (>= 0 iff 2*du + off >= 6)
    --     b_p = 3*du + off - 9  (>= 0 iff 3*du + off >= 9)
    --     a_q = 2*du + off + d.2 - 8
    --     b_q = 3*du + off + d.2 - d.1 - 9
    --   if !isPos (s=-1):
    --     a_p = 2*du - off - 6
    --     b_p = 3*du - off - 9
    --     a_q = 2*du - off - d.2 - 4
    --     b_q = 3*du - off - d.2 + d.1 - 9
    let largeOk := (List.range 32).all fun rem =>
      (List.range 5).all fun off =>
        knightNat.all fun d =>
          if 6 ≤ off + 2 * d.1 + d.2 then true else
          let getBitP (cyc : List (ℕ × ℕ)) (isH : Bool) (du : ℕ) : Bool :=
            let okA := if isPos then 6 ≤ 2 * du + off else 6 + off ≤ 2 * du
            let okB := if isPos then 9 ≤ 3 * du + off else 9 + off ≤ 3 * du
            if !(okA && okB) then false else
            let a := if isPos then 2 * du + off - 6 else 2 * du - off - 6
            let b := if isPos then 3 * du + off - 9 else 3 * du - off - 9
            let phase := (rem + du + 13) % 32
            let st := cyc.getD phase (0, 0)
            (if isH then st.2 else st.1).testBit (a * 34 + b)
          let getBitQ (cyc : List (ℕ × ℕ)) (isH : Bool) (du : ℕ) : Bool :=
            let okA := if isPos then 8 ≤ 2 * du + off + d.2 else 4 + off + d.2 ≤ 2 * du
            let okB := if isPos then 9 + d.1 ≤ 3 * du + off + d.2 else 9 + off + d.2 ≤ 3 * du + d.1
            if !(okA && okB) then false else
            let a := if isPos then 2 * du + off + d.2 - 8 else 2 * du - off - d.2 - 4
            let b := if isPos then 3 * du + off + d.2 - d.1 - 9 else 3 * du + d.1 - off - d.2 - 9
            let phase := (rem + du + 13) % 32
            let st := cyc.getD phase (0, 0)
            (if isH then st.2 else st.1).testBit (a * 34 + b)
          let okRange := (List.range 10).all fun du =>
            (getBitP bCyc true du && getBitP cCyc true du) ||
            (getBitQ bCyc false du == getBitQ cCyc false du)
          let okEnd :=
            (getBitP bCyc true 9 && getBitP cCyc true 9) ||
            (getBitQ bCyc true 9 && getBitQ cCyc true 9)
          okRange && okEnd
    cycOk && smallOk && largeOk
  okInitGrid && okInitHoles && checkDir true specHPPos && checkDir false specHPNeg

set_option maxHeartbeats 4000000 in
lemma boxAll_verified : checkBoxAll = true := by decide +kernel

end BentBox


namespace BentPart3

open BentCore BentCorner BentBox

/-! ### Part A: Unpacking `boxAll_verified` into `initial_agree_16`, `badHole_B_eq`, `straight_edge_ok` -/

lemma copyH_inD_of_not_old {T : ℕ} {t : ℕ} {p : Cell}
    (hnot : (copyBH T 0).2 p = false) (hH : (copyBH T t).2 p = true) :
    inD t p := by
  have hrec : ∀ m : ℕ, (copyBH T m).2 p = true →
      (copyBH T 0).2 p = true ∨
      ∃ w < m, ∃ d ∈ knightList, (copyBH T w).1 (p + d) = true := by
    intro m hm'
    induction m with
    | zero => exact Or.inl hm'
    | succ m ih' =>
      simp only [copyBH, evolve, stepH, Bool.or_eq_true, List.any_eq_true] at hm'
      rcases hm' with hold | ⟨d, hd, hpd⟩
      · rcases ih' hold with h0 | ⟨w, hw, d, hd, hb'⟩
        · exact Or.inl h0
        · exact Or.inr ⟨w, by omega, d, hd, hb'⟩
      · exact Or.inr ⟨m, Nat.lt_succ_self m, d, hd, hpd⟩
  rcases hrec t hH with h0 | ⟨w, hw, d, hd, hb'⟩
  · rw [hnot] at h0; exact Bool.noConfusion h0
  · have hstep := inD_step (copyB_inD T w (p + d) hb') (knightList_neg hd)
    have heq : (p + d) + (-d) = p := by abel
    rw [heq] at hstep
    exact ⟨by have := hstep.1; omega, by have := hstep.2.1; omega, by have := hstep.2.2; omega⟩

lemma copyH_zero_false_of_pos_halfplane {T : ℕ} {p : Cell}
    (h2xy : 0 ≤ 2 * p.1 + p.2) (hne : p ≠ (0, 0)) :
    (copyBH T 0).2 p = false := by
  cases h0 : (copyBH T 0).2 p with
  | false => rfl
  | true =>
    exfalso
    simp only [copyBH, evolve] at h0
    have hbd := baseH_inD T _ h0
    simp only [inD, Prod.fst_add, Prod.snd_add] at hbd
    have h1 : p.1 ≤ 0 := by have := le_trans (le_abs_self _) hbd.1; omega
    have h2 : p.1 + p.2 ≤ 0 := by
      have := le_trans (add_le_add (le_abs_self _) (le_abs_self _)) hbd.2.2; omega
    have hx0 : p.1 = 0 := by omega
    have hy0 : p.2 = 0 := by omega
    exact hne (Prod.ext hx0 hy0)

lemma isBadHoleNat_iff {x y : ℤ} (hx : -116 ≤ x ∧ x ≤ 116) (hy : -116 ≤ y ∧ y ≤ 116) :
    isBadHoleNat (x + 116).toNat (y + 116).toNat = isBadHole (x, y) := by
  unfold isBadHoleNat isBadHole
  by_cases h1 : (x, y) = (-4, 9)
  · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; decide
  · by_cases h2 : (x, y) = (-1, 4)
    · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; decide
    · by_cases h3 : (x, y) = (0, 7)
      · rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩; decide
      · have a1 : ¬ ((x + 116).toNat = 112 ∧ (y + 116).toNat = 125) := by
          rintro ⟨ha, hb⟩; exact h1 (Prod.ext (by omega) (by omega))
        have a2 : ¬ ((x + 116).toNat = 115 ∧ (y + 116).toNat = 120) := by
          rintro ⟨ha, hb⟩; exact h2 (Prod.ext (by omega) (by omega))
        have a3 : ¬ ((x + 116).toNat = 116 ∧ (y + 116).toNat = 123) := by
          rintro ⟨ha, hb⟩; exact h3 (Prod.ext (by omega) (by omega))
        simp only [h1, h2, h3, or_self, decide_false, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          beq_eq_false_iff_ne]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> tauto

lemma mem_knightNat_of_knightList {d : Cell} (hd : d ∈ knightList) :
    ((d.1 + 2).toNat, (d.2 + 2).toNat) ∈ knightNat := by
  simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma initial_agree_16 {k : ℕ} (hk : 8 ≤ k) (p : Cell) (h2xy : 0 ≤ 2 * p.1 + p.2) :
    (baseBH 16).1 p = (copyBH (2 ^ k) 16).1 p ∧
    (isBadHole p = false → (baseBH 16).2 p = (copyBH (2 ^ k) 16).2 p) := by
  by_cases hD : inD 16 p
  · rcases p with ⟨x, y⟩
    have ⟨hx16, hy16, _⟩ := hD
    dsimp only at hx16 hy16
    rw [abs_le] at hx16 hy16
    have hv := boxAll_verified
    unfold checkBoxAll at hv
    simp only [Bool.and_eq_true] at hv
    have hgrid := hv.1.1.1
    rw [traceBox_getD 56 baseBox0 16 (by decide), traceBox_getD 56 copyBox0 16 (by decide)] at hgrid
    set rx : ℕ := (x + 32).toNat
    set ry : ℕ := (y + 32).toNat
    have hrx : rx < 65 := by unfold rx; omega
    have hry : ry < 65 := by unfold ry; omega
    have h1 := List.all_eq_true.mp hgrid rx (List.mem_range.mpr hrx)
    have h2 := List.all_eq_true.mp h1 ry (List.mem_range.mpr hry)
    have hix : 84 + rx = (x + 116).toNat := by unfold rx; omega
    have hiy : 84 + ry = (y + 116).toNat := by unfold ry; omega
    have hge : ¬ (2 * (84 + rx) + (84 + ry) < 348) := by omega
    simp only [hge, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h2
    have hidx : (84 + ry) * boxPitch + (84 + rx) = boxIdx (x, y) := by
      unfold boxIdx boxOff; rw [hix, hiy]
    rw [hidx] at h2
    have hb16 := baseBox_matches 16 (by decide)
    have hc16 := copyBox_matches hk 16 (by decide)
    have hp56 : inD 56 (x, y) := by
      obtain ⟨a, b, c⟩ := hD; exact ⟨by omega, by omega, by omega⟩
    rw [hb16.2.1 x y (by omega) (by omega) (by omega) (by omega),
        hc16.2.1 x y (by omega) (by omega) (by omega) (by omega),
        hb16.2.2 (x, y) hp56, hc16.2.2 (x, y) hp56] at h2
    refine ⟨h2.1, fun hnb => ?_⟩
    rw [hix, hiy, isBadHoleNat_iff (by omega) (by omega), hnb] at h2
    rcases h2.2 with hf | heq
    · exact Bool.noConfusion hf
    · exact heq
  · have hbB : (baseBH 16).1 p = false := by
      cases hv : (baseBH 16).1 p with | false => rfl | true => exact (hD (baseB_inD 16 p hv)).elim
    have hcB : (copyBH (2 ^ k) 16).1 p = false := by
      cases hv : (copyBH (2 ^ k) 16).1 p with | false => rfl | true => exact (hD (copyB_inD (2 ^ k) 16 p hv)).elim
    have hbH : (baseBH 16).2 p = false := by
      cases hv : (baseBH 16).2 p with | false => rfl | true => exact (hD (baseH_inD 16 p hv)).elim
    have hne : p ≠ (0, 0) := by
      rintro rfl; apply hD; unfold inD; decide
    have hcH : (copyBH (2 ^ k) 16).2 p = false := by
      cases hv : (copyBH (2 ^ k) 16).2 p with
      | false => rfl
      | true => exact (hD (copyH_inD_of_not_old (copyH_zero_false_of_pos_halfplane h2xy hne) hv)).elim
    exact ⟨hbB.trans hcB.symm, fun _ => hbH.trans hcH.symm⟩

lemma badHole_nbrs_dead {k : ℕ} (hk : 8 ≤ k) (p : Cell) (hbad : isBadHole p = true)
    (d : Cell) (hd : d ∈ knightList) :
    ∀ t ≥ 16, (baseBH t).1 (p + d) = false ∧ (copyBH (2 ^ k) t).1 (p + d) = false := by
  have hv := boxAll_verified
  unfold checkBoxAll at hv
  simp only [Bool.and_eq_true] at hv
  have hholes := hv.1.1.2
  rw [traceBox_getD 56 baseBox0 16 (by decide), traceBox_getD 56 copyBox0 16 (by decide)] at hholes
  have hpr_mem : ((p.1 + 116).toNat, (p.2 + 116).toNat) ∈ ([(112, 125), (115, 120), (116, 123)] : List (ℕ × ℕ)) := by
    unfold isBadHole at hbad
    rw [decide_eq_true_eq] at hbad
    rcases hbad with rfl | rfl | rfl <;> decide
  have h1 := List.all_eq_true.mp hholes _ hpr_mem
  have h2 := List.all_eq_true.mp h1 _ (mem_knightNat_of_knightList hd)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
  have hp_bnd : -10 ≤ p.1 ∧ p.1 ≤ 10 ∧ -10 ≤ p.2 ∧ p.2 ≤ 10 := by
    unfold isBadHole at hbad; rw [decide_eq_true_eq] at hbad
    rcases hbad with rfl | rfl | rfl <;> decide
  have hd_bnd := knight_delta hd
  have hdx := abs_le.mp hd_bnd.1
  have hdy := abs_le.mp hd_bnd.2.1
  have hidx : ((p.2 + 116).toNat + (d.2 + 2).toNat - 2) * boxPitch +
      ((p.1 + 116).toNat + (d.1 + 2).toNat - 2) = boxIdx (p + d) := by
    unfold boxIdx boxOff boxPitch; simp only [Prod.fst_add, Prod.snd_add]; omega
  rw [hidx] at h2
  have hb16 := baseBox_matches 16 (by decide)
  have hc16 := copyBox_matches hk 16 (by decide)
  have hq56 : inD 56 (p + d) := by
    unfold inD; simp only [Prod.fst_add, Prod.snd_add]
    have a1 : |p.1 + d.1| ≤ 12 := by rw [abs_le]; omega
    have a2 : |p.2 + d.2| ≤ 12 := by rw [abs_le]; omega
    exact ⟨by omega, by omega, by omega⟩
  have hqb := hb16.2.1 (p + d).1 (p + d).2 (by simp only [Prod.fst_add]; omega) (by simp only [Prod.fst_add]; omega)
    (by simp only [Prod.snd_add]; omega) (by simp only [Prod.snd_add]; omega)
  have hqc := hc16.2.1 (p + d).1 (p + d).2 (by simp only [Prod.fst_add]; omega) (by simp only [Prod.fst_add]; omega)
    (by simp only [Prod.snd_add]; omega) (by simp only [Prod.snd_add]; omega)
  rw [Prod.mk.eta] at hqb hqc
  rw [hqb, hqc, hb16.2.2 _ hq56, hc16.2.2 _ hq56] at h2
  intro t ht
  by_cases heq : t = 16
  · subst heq; exact ⟨h2.1.1.1, h2.1.1.2⟩
  · exact ⟨evolve_B_false_of_H _ _ (by omega) _ h2.1.2,
           evolve_B_false_of_H _ _ (by omega) _ h2.2⟩

lemma badHole_B_eq {k : ℕ} (hk : 8 ≤ k) (p : Cell) (hbad : isBadHole p = true) :
    ∀ t ≥ 16, (baseBH t).1 p = (copyBH (2 ^ k) t).1 p := by
  intro t ht
  by_cases ht16 : t = 16
  · subst ht16
    have h2xy : 0 ≤ 2 * p.1 + p.2 := by
      unfold isBadHole at hbad; rw [decide_eq_true_eq] at hbad
      rcases hbad with rfl | rfl | rfl <;> decide
    exact (initial_agree_16 hk p h2xy).1
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have ht'16 : 16 ≤ t' := by omega
    have hzero : ∀ B : Cell → Bool, (∀ d ∈ knightList, B (p + d) = false) → hitCount B p = 0 := by
      intro B hB
      unfold hitCount
      have hempty : knightList.filter (fun d => B (p + d)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro d hd hbd; rw [hB d hd] at hbd; exact Bool.noConfusion hbd
      rw [hempty]; rfl
    have hb0 : hitCount (baseBH t').1 p = 0 :=
      hzero _ (fun d hd => (badHole_nbrs_dead hk p hbad d hd t' ht'16).1)
    have hc0 : hitCount (copyBH (2 ^ k) t').1 p = 0 :=
      hzero _ (fun d hd => (badHole_nbrs_dead hk p hbad d hd t' ht'16).2)
    have h1 : (baseBH (t' + 1)).1 p = (!(baseBH t').2 p && decide (hitCount (baseBH t').1 p = 1)) := rfl
    have h2 : (copyBH (2 ^ k) (t' + 1)).1 p = (!(copyBH (2 ^ k) t').2 p && decide (hitCount (copyBH (2 ^ k) t').1 p = 1)) := rfl
    rw [h1, h2, hb0, hc0]; simp

/-! ### Part B: Unpacking `checkDir` into `straight_edge_ok` -/

lemma hp_cycle_eq (isPos : Bool) (isCopy : Bool) :
    let s : ℤ := if isPos then 1 else -1
    let hs : s = 1 ∨ s = -1 := by cases isPos <;> simp [s]
    let S := specHP s hs
    let st48 := packHPFromBoxNat isPos (iterBox 48 (if isCopy then copyBox0 else baseBox0))
    iterCorner S.mask S.own S.moves 32 st48 = st48 := by
  have hv := boxAll_verified
  unfold checkBoxAll at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  cases isPos with
  | true =>
    have hpos := hv.1.2.1.1
    rw [traceBox_getD 56 baseBox0 48 (by decide), traceBox_getD 56 copyBox0 48 (by decide)] at hpos
    rw [traceCorner_getD _ _ _ 32 _ 32 le_rfl, traceCorner_getD _ _ _ 32 _ 32 le_rfl] at hpos
    cases isCopy
    · exact hpos.1
    · exact hpos.2
  | false =>
    have hneg := hv.2.1.1
    rw [traceBox_getD 56 baseBox0 48 (by decide), traceBox_getD 56 copyBox0 48 (by decide)] at hneg
    rw [traceCorner_getD _ _ _ 32 _ 32 le_rfl, traceCorner_getD _ _ _ 32 _ 32 le_rfl] at hneg
    cases isCopy
    · exact hneg.1
    · exact hneg.2

lemma hp_eval_large (isPos : Bool) {k : ℕ} (hk : 8 ≤ k) (isCopy : Bool)
    {n : ℕ} (hn : 51 ≤ n) {off : ℕ} (hoff : off ≤ 4) {du : ℕ} (hdu : du ≤ 9)
    {dx dy : ℤ} (hdx : |dx| ≤ 2) (hdy : |dy| ≤ 2) (_hdxy : |dx| + |dy| ≤ 3) :
    let s : ℤ := if isPos then 1 else -1
    let hs : s = 1 ∨ s = -1 := by cases isPos <;> simp [s]
    let S := specHP s hs
    let st48 := packHPFromBoxNat isPos (iterBox 48 (if isCopy then copyBox0 else baseBox0))
    let cyc := traceCorner S.mask S.own S.moves 32 st48
    let BH := if isCopy then copyBH (2 ^ k) else baseBH
    let t : ℕ := n + du - 3
    let u : ℤ := (du : ℤ) - 3
    let p : Cell := (s * (n : ℤ) + dx, -2 * s * (n : ℤ) + (off : ℤ) + dy)
    let a : ℤ := 2 * u + s * ((off : ℤ) + dy)
    let b : ℤ := 3 * u + s * ((off : ℤ) + dy - dx)
    let phase : ℕ := (n % 32 + du + 13) % 32
    let getB := if a < 0 ∨ b < 0 then false else (cyc.getD phase (0, 0)).1.testBit (a.toNat * 34 + b.toNat)
    let getH := if a < 0 ∨ b < 0 then false else (cyc.getD phase (0, 0)).2.testBit (a.toNat * 34 + b.toNat)
    getB = (BH t).1 p ∧ getH = (BH t).2 p := by
  intro s hs S st48 cyc BH t u p a b phase getB getH
  have hdx' := abs_le.mp hdx
  have hdy' := abs_le.mp hdy
  have ht_ge : 48 ≤ t := by unfold t; omega
  have ht_z : (t : ℤ) = (n : ℤ) + u := by unfold t u; omega
  have ha_le : a ≤ 20 := by
    unfold a u; cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true]; omega)
  have hb_le : b ≤ 26 := by
    unfold b u; cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true]; omega)
  by_cases hneg : a < 0 ∨ b < 0
  · simp only [getB, getH, hneg, ↓reduceIte]
    have hnotD : ¬ inD t p := by
      intro hD
      obtain ⟨h1, h2, h3⟩ := hD
      have h2' := abs_le.mp h2
      have hxa := le_abs_self p.1; have hxb := neg_le_abs p.1
      have hya := le_abs_self p.2; have hyb := neg_le_abs p.2
      unfold p at h1 h2' h3 hxa hxb hya hyb
      unfold a b u at hneg
      cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at h1 h2' h3 hxa hxb hya hyb hneg; omega)
    have hB0 : (BH t).1 p = false := by
      cases hv : (BH t).1 p with
      | false => rfl
      | true =>
        exfalso; apply hnotD
        cases isCopy with
        | false => exact baseB_inD t p hv
        | true => exact copyB_inD (2 ^ k) t p hv
    have hH0 : (BH t).2 p = false := by
      cases hv : (BH t).2 p with
      | false => rfl
      | true =>
        exfalso; apply hnotD
        cases isCopy with
        | false => exact baseH_inD t p hv
        | true =>
          have hp_not_old : (copyBH (2 ^ k) 0).2 p = false := by
            cases h0 : (copyBH (2 ^ k) 0).2 p with
            | false => rfl
            | true =>
              exfalso
              simp only [copyBH, evolve] at h0
              have hbd := baseH_inD (2 ^ k) _ h0
              simp only [inD, Prod.fst_add, Prod.snd_add] at hbd
              have h1 : p.1 ≤ 0 := by have := le_trans (le_abs_self _) hbd.1; omega
              have h2 : p.1 + p.2 ≤ 0 := by
                have := le_trans (add_le_add (le_abs_self _) (le_abs_self _)) hbd.2.2; omega
              unfold p at h1 h2
              cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at h1 h2; omega)
          exact copyH_inD_of_not_old hp_not_old hv
    exact ⟨hB0.symm, hH0.symm⟩
  · simp only [getB, getH, hneg, ↓reduceIte]
    have ha0 : 0 ≤ a := by omega
    have hb0 : 0 ≤ b := by omega
    have hphase_eq : phase = (t - 48) % 32 := by
      unfold phase t; omega
    have hphase_le : phase ≤ 32 := by unfold phase; omega
    have hper := iterCorner_periodic (mask := S.mask) (own := S.own) (moves := S.moves)
      (st := st48) (r := 0) (per := 32) (by decide)
      (by simpa [iterCorner] using hp_cycle_eq isPos isCopy) (t - 48) (Nat.zero_le _)
    simp only [Nat.zero_add, Nat.sub_zero] at hper
    have hm := (hp_matches_ge48 isPos hk isCopy t ht_ge).2 a.toNat b.toNat
      (by dsimp only [specHP]; omega) (by dsimp only [specHP]; omega)
    have hpitch : S.pitch = 34 := rfl
    change (iterCorner S.mask S.own S.moves (t - 48) st48).1.testBit (a.toNat * S.pitch + b.toNat) = (BH t).1 (S.cellAt t a.toNat b.toNat) ∧
           (iterCorner S.mask S.own S.moves (t - 48) st48).2.testBit (a.toNat * S.pitch + b.toNat) = (BH t).2 (S.cellAt t a.toNat b.toNat) at hm
    rw [hpitch, hper, ← hphase_eq, ← traceCorner_getD S.mask S.own S.moves 32 st48 phase hphase_le] at hm
    have hcell : S.cellAt t a.toNat b.toNat = p := by
      unfold S CornerSpec.cellAt specHP p
      have haz : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
      have hbz : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
      rw [haz, hbz, ht_z]
      unfold a b
      cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true]; apply Prod.ext <;> dsimp only <;> ring)
    rw [hcell] at hm
    exact hm

lemma straight_edge_ok {k : ℕ} (hk : 8 ≤ k) (t : ℕ) (ht : 16 ≤ t) (p : Cell)
    (h2xy : 0 ≤ 2 * p.1 + p.2) (hnb : isBadHole p = false)
    (d : Cell) (hd : d ∈ knightList) (hout : 2 * (p + d).1 + (p + d).2 < 0) :
    ((baseBH t).2 p = true ∧ (copyBH (2 ^ k) t).2 p = true) ∨
      (baseBH t).1 (p + d) = (copyBH (2 ^ k) t).1 (p + d) := by
  have hd_bnd := knight_delta hd
  have hdx := abs_le.mp hd_bnd.1
  have hdy := abs_le.mp hd_bnd.2.1
  have hoff_bnd : 0 ≤ 2 * p.1 + p.2 ∧ 2 * p.1 + p.2 ≤ 4 := by
    have h1 := neg_le_abs d.1
    have h2 := neg_le_abs d.2
    simp only [Prod.fst_add, Prod.snd_add] at hout
    omega
  set off : ℕ := (2 * p.1 + p.2).toNat
  have hoff_le : off ≤ 4 := by omega
  have hoff_z : (off : ℤ) = 2 * p.1 + p.2 := by omega
  have hsgn : (decide (0 ≤ p.1) = true → 0 ≤ p.1) ∧ (decide (0 ≤ p.1) = false → p.1 < 0) := by
    constructor <;> intro h
    · exact of_decide_eq_true h
    · have := of_decide_eq_false h; omega
  generalize decide (0 ≤ p.1) = isPos at hsgn
  set s : ℤ := if isPos then 1 else -1
  set n : ℕ := p.1.natAbs
  have hp_eq : p = (s * (n : ℤ), -2 * s * (n : ℤ) + (off : ℤ)) := by
    have hp1 : p.1 = s * (n : ℤ) := by
      cases isPos with
      | true => have := hsgn.1 rfl; simp only [s, ↓reduceIte]; unfold n; omega
      | false => have := hsgn.2 rfl; simp only [s, Bool.false_eq_true, ↓reduceIte]; unfold n; omega
    have hp2 : -2 * s * (n : ℤ) = -2 * p.1 := by rw [hp1]; ring
    exact Prod.ext hp1 (by omega)
  have hq_eq : p + d = (s * (n : ℤ) + d.1, -2 * s * (n : ℤ) + (off : ℤ) + d.2) := by
    rw [hp_eq]; apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  set d1 : ℕ := (d.1 + 2).toNat
  set d2 : ℕ := (d.2 + 2).toNat
  have hd1z : (d1 : ℤ) = d.1 + 2 := by unfold d1; omega
  have hd2z : (d2 : ℤ) = d.2 + 2 := by unfold d2; omega
  have hd_nat : (d1, d2) ∈ knightNat := mem_knightNat_of_knightList hd
  have hcond_d : ¬ (6 ≤ off + 2 * d1 + d2) := by
    simp only [Prod.fst_add, Prod.snd_add] at hout; omega
  -- Case 1: t < n - 3 -> q is outside D_t!
  by_cases hEarly : (t : ℤ) < (n : ℤ) - 3
  · right
    have hq_out : ¬ inD t (p + d) := by
      intro hD
      have h2 := abs_le.mp hD.2.1
      rw [hq_eq] at h2; dsimp only at h2
      cases isPos with
      | true => simp only [s, ↓reduceIte] at h2; omega
      | false => simp only [s, Bool.false_eq_true, ↓reduceIte] at h2; omega
    have hb0 : (baseBH t).1 (p + d) = false := by
      cases hv : (baseBH t).1 (p + d) with | false => rfl | true => exact (hq_out (baseB_inD t _ hv)).elim
    have hc0 : (copyBH (2 ^ k) t).1 (p + d) = false := by
      cases hv : (copyBH (2 ^ k) t).1 (p + d) with | false => rfl | true => exact (hq_out (copyB_inD (2 ^ k) t _ hv)).elim
    exact hb0.trans hc0.symm
  -- Unpack checkBoxAll
  have hv := boxAll_verified
  unfold checkBoxAll at hv
  simp only [Bool.and_eq_true] at hv
  by_cases hSmall : n ≤ 50
  · -- Small n <= 50: use smallOk from checkDir
    have hdir : ((List.range 51).all fun n =>
      (List.range 5).all fun off =>
        let ix := if isPos then 116 + n else 116 - n
        let iy := if isPos then 116 + off - 2 * n else 116 + 2 * n + off
        if isBadHoleNat ix iy then true else
        knightNat.all fun d =>
          if 6 ≤ off + 2 * d.1 + d.2 then true else
          let qx := ix + d.1 - 2
          let qy := iy + d.2 - 2
          let ip := iy * boxPitch + ix
          let iq := qy * boxPitch + qx
          let tStart := max 16 (n - 3)
          let tEnd := max 16 (n + 6)
          let okRange := (List.range (tEnd + 1 - tStart)).all fun du =>
            let t := tStart + du
            let bt := (traceBox 56 baseBox0).getD t (0, 0)
            let ct := (traceBox 56 copyBox0).getD t (0, 0)
            (bt.2.testBit ip && ct.2.testBit ip) || (bt.1.testBit iq == ct.1.testBit iq)
          let bEnd := (traceBox 56 baseBox0).getD tEnd (0, 0)
          let cEnd := (traceBox 56 copyBox0).getD tEnd (0, 0)
          let okEnd := (bEnd.2.testBit ip && cEnd.2.testBit ip) || (bEnd.2.testBit iq && cEnd.2.testBit iq)
          okRange && okEnd) = true := by
      cases isPos
      · exact hv.2.1.2
      · exact hv.1.2.1.2
    have h1 := List.all_eq_true.mp hdir n (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 off (List.mem_range.mpr (by omega))
    have hix_eq : (if isPos then 116 + n else 116 - n) = (p.1 + 116).toNat := by
      rw [hp_eq]; dsimp only; cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true]; omega)
    have hiy_eq : (if isPos then 116 + off - 2 * n else 116 + 2 * n + off) = (p.2 + 116).toNat := by
      rw [hp_eq]; dsimp only; cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true]; omega)
    have hp56 : inD 56 p := by
      rw [hp_eq]; unfold inD; dsimp only
      cases isPos with
      | true =>
        simp only [s, ↓reduceIte]
        have a1 : |(1 : ℤ) * (n : ℤ)| ≤ 50 := by rw [abs_le]; omega
        have a2 : |-2 * (1 : ℤ) * (n : ℤ) + (off : ℤ)| ≤ 104 := by rw [abs_le]; omega
        exact ⟨by omega, by omega, by omega⟩
      | false =>
        simp only [s, Bool.false_eq_true, ↓reduceIte]
        have a1 : |(-1 : ℤ) * (n : ℤ)| ≤ 50 := by rw [abs_le]; omega
        have a2 : |-2 * (-1 : ℤ) * (n : ℤ) + (off : ℤ)| ≤ 104 := by rw [abs_le]; omega
        exact ⟨by omega, by omega, by omega⟩
    have hp_box : -116 ≤ p.1 ∧ p.1 ≤ 116 ∧ -116 ≤ p.2 ∧ p.2 ≤ 116 := by
      obtain ⟨a, b, _⟩ := hp56; rw [abs_le] at a b; omega
    have hq56 : inD 56 (p + d) := by
      rw [hq_eq]; unfold inD; dsimp only
      cases isPos with
      | true =>
        simp only [s, ↓reduceIte]
        have a1 : |(1 : ℤ) * (n : ℤ) + d.1| ≤ 52 := by rw [abs_le]; omega
        have a2 : |-2 * (1 : ℤ) * (n : ℤ) + (off : ℤ) + d.2| ≤ 106 := by rw [abs_le]; omega
        exact ⟨by omega, by omega, by omega⟩
      | false =>
        simp only [s, Bool.false_eq_true, ↓reduceIte]
        have a1 : |(-1 : ℤ) * (n : ℤ) + d.1| ≤ 52 := by rw [abs_le]; omega
        have a2 : |-2 * (-1 : ℤ) * (n : ℤ) + (off : ℤ) + d.2| ≤ 106 := by rw [abs_le]; omega
        exact ⟨by omega, by omega, by omega⟩
    have hq_box : -116 ≤ (p + d).1 ∧ (p + d).1 ≤ 116 ∧ -116 ≤ (p + d).2 ∧ (p + d).2 ≤ 116 := by
      obtain ⟨a, b, _⟩ := hq56; rw [abs_le] at a b; omega
    have hnb_nat : isBadHoleNat (if isPos then 116 + n else 116 - n)
        (if isPos then 116 + off - 2 * n else 116 + 2 * n + off) = false := by
      rw [hix_eq, hiy_eq, isBadHoleNat_iff ⟨hp_box.1, hp_box.2.1⟩ ⟨hp_box.2.2.1, hp_box.2.2.2⟩, Prod.mk.eta, hnb]
    dsimp only at h2
    rw [hnb_nat] at h2
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    have h3 := List.all_eq_true.mp h2 (d1, d2) hd_nat
    simp only [hcond_d, ↓reduceIte, Bool.and_eq_true] at h3
    have hip_eq : (if isPos then 116 + off - 2 * n else 116 + 2 * n + off) * boxPitch +
        (if isPos then 116 + n else 116 - n) = boxIdx p := by
      rw [hix_eq, hiy_eq]; rfl
    have hiq_eq : ((if isPos then 116 + off - 2 * n else 116 + 2 * n + off) + d2 - 2) * boxPitch +
        ((if isPos then 116 + n else 116 - n) + d1 - 2) = boxIdx (p + d) := by
      rw [hix_eq, hiy_eq]; unfold boxIdx boxOff boxPitch; simp only [Prod.fst_add, Prod.snd_add]; omega
    rw [hip_eq, hiq_eq] at h3
    set tStart := max 16 (n - 3)
    set tEnd := max 16 (n + 6)
    have htEnd56 : tEnd ≤ 56 := by unfold tEnd; omega
    by_cases hIn : t ≤ tEnd
    · have hdu : t - tStart < tEnd + 1 - tStart := by unfold tStart tEnd; omega
      have h4 := List.all_eq_true.mp h3.1 (t - tStart) (List.mem_range.mpr hdu)
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h4
      have hteq : tStart + (t - tStart) = t := by unfold tStart; omega
      rw [hteq, traceBox_getD 56 baseBox0 t (by omega), traceBox_getD 56 copyBox0 t (by omega)] at h4
      have hb := baseBox_matches t (by omega)
      have hc := copyBox_matches hk t (by omega)
      rw [hb.2.2 p hp56, hc.2.2 p hp56] at h4
      have hqb1 := hb.2.1 (p + d).1 (p + d).2 hq_box.1 hq_box.2.1 hq_box.2.2.1 hq_box.2.2.2
      have hqc1 := hc.2.1 (p + d).1 (p + d).2 hq_box.1 hq_box.2.1 hq_box.2.2.1 hq_box.2.2.2
      rw [Prod.mk.eta] at hqb1 hqc1
      rw [hqb1, hqc1] at h4
      exact h4
    · have hEnd := h3.2
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hEnd
      rw [traceBox_getD 56 baseBox0 tEnd htEnd56, traceBox_getD 56 copyBox0 tEnd htEnd56] at hEnd
      have hb := baseBox_matches tEnd htEnd56
      have hc := copyBox_matches hk tEnd htEnd56
      rw [hb.2.2 p hp56, hc.2.2 p hp56, hb.2.2 (p + d) hq56, hc.2.2 (p + d) hq56] at hEnd
      rcases hEnd with ⟨hp1, hp2⟩ | ⟨hq1, hq2⟩
      · left; exact ⟨evolve_H_mono _ _ (by omega) p hp1, evolve_H_mono _ _ (by omega) p hp2⟩
      · right
        have hb0 : (baseBH t).1 (p + d) = false :=
          evolve_B_false_of_H _ _ (by unfold tEnd at hIn; omega) (p + d) hq1
        have hc0 : (copyBH (2 ^ k) t).1 (p + d) = false :=
          evolve_B_false_of_H _ _ (by unfold tEnd at hIn; omega) (p + d) hq2
        exact hb0.trans hc0.symm
  · -- Large n >= 51: use largeOk from checkDir
    have hn51 : 51 ≤ n := by omega
    have hs_pf : s = 1 ∨ s = -1 := by cases isPos <;> simp [s]
    set S := specHP s hs_pf
    have hdir : ((List.range 32).all fun rem =>
      (List.range 5).all fun off =>
        knightNat.all fun d =>
          if 6 ≤ off + 2 * d.1 + d.2 then true else
          let bCyc := traceCorner S.mask S.own S.moves 32 (packHPFromBoxNat isPos ((traceBox 56 baseBox0).getD 48 (0, 0)))
          let cCyc := traceCorner S.mask S.own S.moves 32 (packHPFromBoxNat isPos ((traceBox 56 copyBox0).getD 48 (0, 0)))
          let getBitP (cyc : List (ℕ × ℕ)) (isH : Bool) (du : ℕ) : Bool :=
            let okA := if isPos then 6 ≤ 2 * du + off else 6 + off ≤ 2 * du
            let okB := if isPos then 9 ≤ 3 * du + off else 9 + off ≤ 3 * du
            if !(okA && okB) then false else
            let a := if isPos then 2 * du + off - 6 else 2 * du - off - 6
            let b := if isPos then 3 * du + off - 9 else 3 * du - off - 9
            let phase := (rem + du + 13) % 32
            let st := cyc.getD phase (0, 0)
            (if isH then st.2 else st.1).testBit (a * 34 + b)
          let getBitQ (cyc : List (ℕ × ℕ)) (isH : Bool) (du : ℕ) : Bool :=
            let okA := if isPos then 8 ≤ 2 * du + off + d.2 else 4 + off + d.2 ≤ 2 * du
            let okB := if isPos then 9 + d.1 ≤ 3 * du + off + d.2 else 9 + off + d.2 ≤ 3 * du + d.1
            if !(okA && okB) then false else
            let a := if isPos then 2 * du + off + d.2 - 8 else 2 * du - off - d.2 - 4
            let b := if isPos then 3 * du + off + d.2 - d.1 - 9 else 3 * du + d.1 - off - d.2 - 9
            let phase := (rem + du + 13) % 32
            let st := cyc.getD phase (0, 0)
            (if isH then st.2 else st.1).testBit (a * 34 + b)
          let okRange := (List.range 10).all fun du =>
            (getBitP bCyc true du && getBitP cCyc true du) ||
            (getBitQ bCyc false du == getBitQ cCyc false du)
          let okEnd :=
            (getBitP bCyc true 9 && getBitP cCyc true 9) ||
            (getBitQ bCyc true 9 && getBitQ cCyc true 9)
          okRange && okEnd) = true := by
      cases isPos
      · exact hv.2.2
      · exact hv.1.2.2
    have h1 := List.all_eq_true.mp hdir (n % 32) (List.mem_range.mpr (Nat.mod_lt n (by decide)))
    have h2 := List.all_eq_true.mp h1 off (List.mem_range.mpr (by omega))
    have h3 := List.all_eq_true.mp h2 (d1, d2) hd_nat
    simp only [hcond_d, ↓reduceIte, Bool.and_eq_true] at h3
    rw [traceBox_getD 56 baseBox0 48 (by decide), traceBox_getD 56 copyBox0 48 (by decide)] at h3
    have hgetP : ∀ (isCopy : Bool) (isH : Bool) (du : ℕ), du ≤ 9 →
        let st48 := packHPFromBoxNat isPos (iterBox 48 (if isCopy then copyBox0 else baseBox0))
        let cyc := traceCorner S.mask S.own S.moves 32 st48
        let okA : Bool := if isPos then decide (6 ≤ 2 * du + off) else decide (6 + off ≤ 2 * du)
        let okB : Bool := if isPos then decide (9 ≤ 3 * du + off) else decide (9 + off ≤ 3 * du)
        (if !(okA && okB) then false else
          let a := if isPos then 2 * du + off - 6 else 2 * du - off - 6
          let b := if isPos then 3 * du + off - 9 else 3 * du - off - 9
          let phase := (n % 32 + du + 13) % 32
          let st := cyc.getD phase (0, 0)
          (if isH then st.2 else st.1).testBit (a * 34 + b)) =
        (let BH := if isCopy then copyBH (2 ^ k) else baseBH
         let st := BH (n + du - 3)
         if isH then st.2 p else st.1 p) := by
      intro isCopy isH du hdu
      have hev := hp_eval_large isPos hk isCopy hn51 hoff_le hdu (dx := 0) (dy := 0)
        (by decide) (by decide) (by decide)
      have hp0 : (s * (n : ℤ) + 0, -2 * s * (n : ℤ) + (off : ℤ) + 0) = p := by rw [hp_eq]; simp
      dsimp only at hev
      rw [hp0] at hev
      have hcond : (!(if isPos then decide (6 ≤ 2 * du + off) else decide (6 + off ≤ 2 * du)) ||
          !(if isPos then decide (9 ≤ 3 * du + off) else decide (9 + off ≤ 3 * du))) =
          decide (2 * ((du : ℤ) - 3) + s * ((off : ℤ) + 0) < 0 ∨
                  3 * ((du : ℤ) - 3) + s * ((off : ℤ) + 0 - 0) < 0) := by
        cases isPos
        · simp only [s, ↓reduceIte, Bool.false_eq_true]
          by_cases hA : 6 + off ≤ 2 * du <;> by_cases hB : 9 + off ≤ 3 * du <;>
            simp only [hA, hB, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or] <;>
            (first | exact (decide_eq_true (by omega)).symm | exact (decide_eq_false (by omega)).symm)
        · simp only [s, ↓reduceIte, Bool.false_eq_true]
          by_cases hA : 6 ≤ 2 * du + off <;> by_cases hB : 9 ≤ 3 * du + off <;>
            simp only [hA, hB, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or] <;>
            (first | exact (decide_eq_true (by omega)).symm | exact (decide_eq_false (by omega)).symm)
      by_cases hneg : 2 * ((du : ℤ) - 3) + s * ((off : ℤ) + 0) < 0 ∨
          3 * ((du : ℤ) - 3) + s * ((off : ℤ) + 0 - 0) < 0
      · have htrue : (!((if isPos then decide (6 ≤ 2 * du + off) else decide (6 + off ≤ 2 * du)) &&
            (if isPos then decide (9 ≤ 3 * du + off) else decide (9 + off ≤ 3 * du)))) = true := by
          rw [Bool.not_and, hcond]; exact decide_eq_true hneg
        dsimp only
        rw [htrue]; simp only [↓reduceIte]
        have hneg' : 2 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + 0) < 0 ∨
            3 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + 0 - 0) < 0 := hneg
        simp only [hneg', ↓reduceIte] at hev
        cases isH
        · exact hev.1
        · exact hev.2
      · have hfalse : (!((if isPos then decide (6 ≤ 2 * du + off) else decide (6 + off ≤ 2 * du)) &&
            (if isPos then decide (9 ≤ 3 * du + off) else decide (9 + off ≤ 3 * du)))) = false := by
          rw [Bool.not_and, hcond]; exact decide_eq_false hneg
        dsimp only
        rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hneg' : ¬ (2 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + 0) < 0 ∨
            3 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + 0 - 0) < 0) := hneg
        simp only [hneg', ↓reduceIte] at hev
        have ha_eq : (if isPos then 2 * du + off - 6 else 2 * du - off - 6) =
            (2 * ((du : ℤ) - 3) + s * ((off : ℤ) + 0)).toNat := by
          cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at hneg ⊢; omega)
        have hb_eq : (if isPos then 3 * du + off - 9 else 3 * du - off - 9) =
            (3 * ((du : ℤ) - 3) + s * ((off : ℤ) + 0 - 0)).toNat := by
          cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at hneg ⊢; omega)
        rw [ha_eq, hb_eq]
        cases isH
        · exact hev.1
        · exact hev.2
    have hgetQ : ∀ (isCopy : Bool) (isH : Bool) (du : ℕ), du ≤ 9 →
        let st48 := packHPFromBoxNat isPos (iterBox 48 (if isCopy then copyBox0 else baseBox0))
        let cyc := traceCorner S.mask S.own S.moves 32 st48
        let okA : Bool := if isPos then decide (8 ≤ 2 * du + off + d2) else decide (4 + off + d2 ≤ 2 * du)
        let okB : Bool := if isPos then decide (9 + d1 ≤ 3 * du + off + d2) else decide (9 + off + d2 ≤ 3 * du + d1)
        (if !(okA && okB) then false else
          let a := if isPos then 2 * du + off + d2 - 8 else 2 * du - off - d2 - 4
          let b := if isPos then 3 * du + off + d2 - d1 - 9 else 3 * du + d1 - off - d2 - 9
          let phase := (n % 32 + du + 13) % 32
          let st := cyc.getD phase (0, 0)
          (if isH then st.2 else st.1).testBit (a * 34 + b)) =
        (let BH := if isCopy then copyBH (2 ^ k) else baseBH
         let st := BH (n + du - 3)
         if isH then st.2 (p + d) else st.1 (p + d)) := by
      intro isCopy isH du hdu
      have hev := hp_eval_large isPos hk isCopy hn51 hoff_le hdu hd_bnd.1 hd_bnd.2.1 (by omega)
      dsimp only at hev
      rw [← hq_eq] at hev
      have hcond : (!(if isPos then decide (8 ≤ 2 * du + off + d2) else decide (4 + off + d2 ≤ 2 * du)) ||
          !(if isPos then decide (9 + d1 ≤ 3 * du + off + d2) else decide (9 + off + d2 ≤ 3 * du + d1))) =
          decide (2 * ((du : ℤ) - 3) + s * ((off : ℤ) + d.2) < 0 ∨
                  3 * ((du : ℤ) - 3) + s * ((off : ℤ) + d.2 - d.1) < 0) := by
        cases isPos
        · simp only [s, ↓reduceIte, Bool.false_eq_true]
          by_cases hA : 4 + off + d2 ≤ 2 * du <;> by_cases hB : 9 + off + d2 ≤ 3 * du + d1 <;>
            simp only [hA, hB, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or] <;>
            (first | exact (decide_eq_true (by omega)).symm | exact (decide_eq_false (by omega)).symm)
        · simp only [s, ↓reduceIte, Bool.false_eq_true]
          by_cases hA : 8 ≤ 2 * du + off + d2 <;> by_cases hB : 9 + d1 ≤ 3 * du + off + d2 <;>
            simp only [hA, hB, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or] <;>
            (first | exact (decide_eq_true (by omega)).symm | exact (decide_eq_false (by omega)).symm)
      by_cases hneg : 2 * ((du : ℤ) - 3) + s * ((off : ℤ) + d.2) < 0 ∨
          3 * ((du : ℤ) - 3) + s * ((off : ℤ) + d.2 - d.1) < 0
      · have htrue : (!((if isPos then decide (8 ≤ 2 * du + off + d2) else decide (4 + off + d2 ≤ 2 * du)) &&
            (if isPos then decide (9 + d1 ≤ 3 * du + off + d2) else decide (9 + off + d2 ≤ 3 * du + d1)))) = true := by
          rw [Bool.not_and, hcond]; exact decide_eq_true hneg
        dsimp only
        rw [htrue]; simp only [↓reduceIte]
        have hneg' : 2 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + d.2) < 0 ∨
            3 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + d.2 - d.1) < 0 := hneg
        simp only [hneg', ↓reduceIte] at hev
        cases isH
        · exact hev.1
        · exact hev.2
      · have hfalse : (!((if isPos then decide (8 ≤ 2 * du + off + d2) else decide (4 + off + d2 ≤ 2 * du)) &&
            (if isPos then decide (9 + d1 ≤ 3 * du + off + d2) else decide (9 + off + d2 ≤ 3 * du + d1)))) = false := by
          rw [Bool.not_and, hcond]; exact decide_eq_false hneg
        dsimp only
        rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hneg' : ¬ (2 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + d.2) < 0 ∨
            3 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + d.2 - d.1) < 0) := hneg
        simp only [hneg', ↓reduceIte] at hev
        have ha_eq : (if isPos then 2 * du + off + d2 - 8 else 2 * du - off - d2 - 4) =
            (2 * ((du : ℤ) - 3) + s * ((off : ℤ) + d.2)).toNat := by
          cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at hneg ⊢; omega)
        have hb_eq : (if isPos then 3 * du + off + d2 - d1 - 9 else 3 * du + d1 - off - d2 - 9) =
            (3 * ((du : ℤ) - 3) + s * ((off : ℤ) + d.2 - d.1)).toNat := by
          cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at hneg ⊢; omega)
        rw [ha_eq, hb_eq]
        cases isH
        · exact hev.1
        · exact hev.2
    have hdecide_ite : ∀ (b : Bool) (P Q : Prop) [Decidable P] [Decidable Q],
        decide (if b then P else Q) = if b then decide P else decide Q := by
      intro b _ _ _ _; cases b <;> rfl
    by_cases hIn : t ≤ n + 6
    · set du : ℕ := t + 3 - n
      have hdu : du < 10 := by unfold du; omega
      have h4 := List.all_eq_true.mp h3.1 du (List.mem_range.mpr hdu)
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hdecide_ite] at h4
      have hteq : n + du - 3 = t := by unfold du; omega
      have hpB := hgetP false true du (by omega)
      have hpC := hgetP true true du (by omega)
      have hqB := hgetQ false false du (by omega)
      have hqC := hgetQ true false du (by omega)
      simp only [↓reduceIte, Bool.false_eq_true] at hpB hpC hqB hqC h4
      rw [hteq] at hpB hpC hqB hqC
      rw [hpB, hpC, hqB, hqC] at h4
      exact h4
    · have hEnd := h3.2
      simp only [Bool.or_eq_true, Bool.and_eq_true, hdecide_ite] at hEnd
      have hteq : n + 9 - 3 = n + 6 := by omega
      have hpB := hgetP false true 9 le_rfl
      have hpC := hgetP true true 9 le_rfl
      have hqB := hgetQ false true 9 le_rfl
      have hqC := hgetQ true true 9 le_rfl
      simp only [↓reduceIte, Bool.false_eq_true] at hpB hpC hqB hqC hEnd
      rw [hteq] at hpB hpC hqB hqC
      rw [hpB, hpC, hqB, hqC] at hEnd
      rcases hEnd with ⟨hp1, hp2⟩ | ⟨hq1, hq2⟩
      · left; exact ⟨evolve_H_mono _ _ (by omega) p hp1, evolve_H_mono _ _ (by omega) p hp2⟩
      · right
        have hb0 : (baseBH t).1 (p + d) = false :=
          evolve_B_false_of_H _ _ (by omega) (p + d) hq1
        have hc0 : (copyBH (2 ^ k) t).1 (p + d) = false :=
          evolve_B_false_of_H _ _ (by omega) (p + d) hq2
        exact hb0.trans hc0.symm

end BentPart3


namespace BentStrip

open BentCore BentCorner

/-! ### Part 1: Pure Bool-valued Strip Automaton (`c = 2` axial, `c = 3` diagonal, `d ≤ 14`) -/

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
  decide (p.2 ≤ 14) && stripAllowed wall p.1 &&
    !(decide (c ≤ p.2) && H (p.1, p.2 - c)) &&
    decide (stripHitCount c B p.1 p.2 = 1)

def stripStepH (c : ℕ) (wall : Bool) (B H : ℤ × ℕ → Bool) (p : ℤ × ℕ) : Bool :=
  decide (p.2 ≤ 14) && stripAllowed wall p.1 &&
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

/-- Erasing preexisting marks outside radius 14 of `S` preserves all births `B_s` and all marks
    at `d < c * s` (in particular ALL of `B_16` and `H_16` on `d ≤ 14`!). -/
lemma strip_erase_marks {c : ℕ} (hc : c = 2 ∨ c = 3) (wall : Bool)
    (B0 H0 H0' : ℤ × ℕ → Bool) (S : ℤ → Prop)
    (hS : ∀ (h : ℤ) (d : ℕ), B0 (h, d) = true → d = 0 ∧ S h)
    (hH : ∀ h d, d ≤ 14 → (∃ u, S u ∧ |h - u| ≤ 14) → H0 (h, d) = H0' (h, d)) :
    ∀ s : ℕ,
      (∀ p, (stripEvolve c wall B0 H0 s).1 p = (stripEvolve c wall B0 H0' s).1 p) ∧
      (∀ h d, d ≤ 14 →
        (d < c * s ∨ ∃ u, S u ∧ |h - u| ≤ 14 - ((d : ℤ) - (c : ℤ) * (s : ℤ))) →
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
      by_cases hd14 : d ≤ 14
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

lemma strip_erase_marks_16 {c : ℕ} (hc : c = 2 ∨ c = 3) (wall : Bool)
    (B0 H0 H0' : ℤ × ℕ → Bool) (S : ℤ → Prop)
    (hS : ∀ (h : ℤ) (d : ℕ), B0 (h, d) = true → d = 0 ∧ S h)
    (hH : ∀ h d, d ≤ 14 → (∃ u, S u ∧ |h - u| ≤ 14) → H0 (h, d) = H0' (h, d)) :
    (∀ p, (stripEvolve c wall B0 H0 16).1 p = (stripEvolve c wall B0 H0' 16).1 p) ∧
    (∀ h d, d ≤ 14 → (stripEvolve c wall B0 H0 16).2 (h, d) = (stripEvolve c wall B0 H0' 16).2 (h, d)) := by
  have h := strip_erase_marks hc wall B0 H0 H0' S hS hH 16
  refine ⟨h.1, fun h' d hd => h.2 h' d hd (Or.inl (by rcases hc with rfl | rfl <;> omega))⟩

/-- Causal cone locality on `[a, b]` over `N` steps (`N = 16` for blocks, or `N = r` for `Following the turn`)! -/
lemma strip_local {c : ℕ} (hc : c = 2 ∨ c = 3) (wall1 wall2 : Bool)
    (B0 H0 B0' H0' : ℤ × ℕ → Bool) (N : ℕ) (a b : ℤ)
    (hwall : wall1 = wall2 ∨ 1 ≤ a - (N : ℤ) - 14)
    (hinit : ∀ (h : ℤ) (d : ℕ), d ≤ 14 →
      a - (N : ℤ) - (14 - (d : ℤ)) ≤ h → h ≤ b + (N : ℤ) + (14 - (d : ℤ)) →
      B0 (h, d) = B0' (h, d) ∧ H0 (h, d) = H0' (h, d)) :
    ∀ s ≤ N, ∀ (h : ℤ) (d : ℕ), d ≤ 14 →
      a - ((N - s : ℕ) : ℤ) - (14 - (d : ℤ)) ≤ h →
      h ≤ b + ((N - s : ℕ) : ℤ) + (14 - (d : ℤ)) →
      (stripEvolve c wall1 B0 H0 s).1 (h, d) = (stripEvolve c wall2 B0' H0' s).1 (h, d) ∧
      (stripEvolve c wall1 B0 H0 s).2 (h, d) = (stripEvolve c wall2 B0' H0' s).2 (h, d) := by
  intro (s : ℕ) hs
  induction s with
  | zero =>
    intro h d hd h1 h2
    simp only [Nat.sub_zero] at h1 h2
    exact hinit h d hd h1 h2
  | succ s ih =>
    intro h d hd h1 h2
    have ihs := ih (by omega)
    have hns : ((N - s : ℕ) : ℤ) = ((N - (s + 1) : ℕ) : ℤ) + 1 := by omega
    have hall : stripAllowed wall1 h = stripAllowed wall2 h := by
      rcases hwall with rfl | hpos
      · rfl
      · have hh1 : 1 ≤ h := by omega
        unfold stripAllowed
        simp [hh1]
    have hHprev : c ≤ d →
        (stripEvolve c wall1 B0 H0 s).2 (h, d - c) =
        (stripEvolve c wall2 B0' H0' s).2 (h, d - c) := by
      intro hcd
      have hdcast : ((d - c : ℕ) : ℤ) = (d : ℤ) - (c : ℤ) := Nat.cast_sub hcd
      exact (ihs h (d - c) (by omega) (by rw [hdcast, hns]; rcases hc with rfl | rfl <;> omega)
        (by rw [hdcast, hns]; rcases hc with rfl | rfl <;> omega)).2
    have hBprev : ∀ m ∈ stripMoves c, m.2 ≤ d →
        (stripEvolve c wall1 B0 H0 s).1 (h - m.1, d - m.2) =
        (stripEvolve c wall2 B0' H0' s).1 (h - m.1, d - m.2) := by
      intro m hm hmd
      obtain ⟨mb1, _, _⟩ := stripMoves_bounds hc hm
      have hdcast : ((d - m.2 : ℕ) : ℤ) = (d : ℤ) - (m.2 : ℤ) := Nat.cast_sub hmd
      have hm1 : -((1 : ℤ) + (m.2 : ℤ)) ≤ m.1 ∧ m.1 ≤ 1 + (m.2 : ℤ) := abs_le.mp mb1
      exact (ihs (h - m.1) (d - m.2) (by omega)
        (by rw [hdcast, hns]; omega) (by rw [hdcast, hns]; omega)).1
    have hcnt : stripHitCount c (stripEvolve c wall1 B0 H0 s).1 h d =
        stripHitCount c (stripEvolve c wall2 B0' H0' s).1 h d := by
      unfold stripHitCount
      congr 1
      apply List.filter_congr
      intro m hm
      by_cases hmd : m.2 ≤ d
      · simp only [hmd, decide_true, Bool.true_and]; exact hBprev m hm hmd
      · simp [hmd]
    have hany : (stripMoves c).any (fun m => decide (m.2 ≤ d) && (stripEvolve c wall1 B0 H0 s).1 (h - m.1, d - m.2)) =
        (stripMoves c).any (fun m => decide (m.2 ≤ d) && (stripEvolve c wall2 B0' H0' s).1 (h - m.1, d - m.2)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor <;> (rintro ⟨m, hm, hmd, hb⟩; exact ⟨m, hm, hmd, by first | rwa [← hBprev m hm hmd] | rwa [hBprev m hm hmd]⟩)
    constructor
    · simp only [stripEvolve, stripStepB, hall, hcnt]
      by_cases hcd : c ≤ d
      · simp only [hcd, decide_true, Bool.true_and, hHprev hcd]
      · simp [hcd]
    · simp only [stripEvolve, stripStepH, hall, hany]
      by_cases hcd : c ≤ d
      · simp only [hcd, decide_true, Bool.true_and, hHprev hcd]
      · simp [hcd]

/-- Wall no-return lemma: when all seeds are at `h ≥ 16` (`d = 0`) and `H0, H0'` agree on `h ≥ 1`
    and vanish on `h ≤ 0`, `wall = true` and `wall = false` agree on `s + d < h + 16`! -/
lemma strip_wall_no_return (B0 H0 H0' : ℤ × ℕ → Bool)
    (hB0 : ∀ (h : ℤ) (d : ℕ), B0 (h, d) = true → d = 0 ∧ 16 ≤ h)
    (hH0_eq : ∀ (h : ℤ) (d : ℕ), d ≤ 14 → 1 ≤ h → H0 (h, d) = H0' (h, d))
    (hH0_zero : ∀ (h : ℤ) (d : ℕ), h ≤ 0 → H0 (h, d) = false ∧ H0' (h, d) = false) :
    ∀ (s : ℕ), s ≤ 16 → ∀ (h : ℤ) (d : ℕ), d ≤ 14 → (s : ℤ) + (d : ℤ) < h + 16 →
      (stripEvolve 3 true B0 H0 s).1 (h, d) = (stripEvolve 3 false B0 H0' s).1 (h, d) ∧
      (stripEvolve 3 true B0 H0 s).2 (h, d) = (stripEvolve 3 false B0 H0' s).2 (h, d) := by
  have hBge : ∀ (w : Bool) (Hinit : ℤ × ℕ → Bool) (s : ℕ) (h : ℤ) (d : ℕ),
      (stripEvolve 3 w B0 Hinit s).1 (h, d) = true → 16 - (s : ℤ) - (d : ℤ) ≤ h := by
    intro w Hinit s h d hb
    obtain ⟨u, hu, hdist, _⟩ := strip_B_reach (Or.inr rfl) w B0 Hinit (fun x => 16 ≤ x) hB0 s h d hb
    have := neg_abs_le (h - u)
    omega
  intro (s : ℕ) hs
  induction s with
  | zero =>
    intro h d hd hcond
    constructor
    · rfl
    · by_cases hh : 1 ≤ h
      · exact hH0_eq h d hd hh
      · have hz := hH0_zero h d (by omega)
        exact hz.1.trans hz.2.symm
  | succ s ih =>
    intro h d hd hcond
    have ihs := ih (by omega)
    by_cases hh : 1 ≤ h
    · have hall : stripAllowed true h = stripAllowed false h := by
        unfold stripAllowed; simp [hh]
      have hHprev : 3 ≤ d →
          (stripEvolve 3 true B0 H0 s).2 (h, d - 3) = (stripEvolve 3 false B0 H0' s).2 (h, d - 3) := by
        intro h3
        have hdcast : ((d - 3 : ℕ) : ℤ) = (d : ℤ) - 3 := Nat.cast_sub h3
        exact (ihs h (d - 3) (by omega) (by rw [hdcast]; push_cast at hcond; omega)).2
      have hBprev : ∀ m ∈ stripMoves 3, m.2 ≤ d →
          (stripEvolve 3 true B0 H0 s).1 (h - m.1, d - m.2) =
          (stripEvolve 3 false B0 H0' s).1 (h - m.1, d - m.2) := by
        intro m hm hmd
        obtain ⟨mb1, _, _⟩ := stripMoves_bounds (Or.inr rfl) hm
        have hdcast : ((d - m.2 : ℕ) : ℤ) = (d : ℤ) - (m.2 : ℤ) := Nat.cast_sub hmd
        have hm1 : -((1 : ℤ) + (m.2 : ℤ)) ≤ m.1 ∧ m.1 ≤ 1 + (m.2 : ℤ) := abs_le.mp mb1
        exact (ihs (h - m.1) (d - m.2) (by omega) (by rw [hdcast]; push_cast at hcond; omega)).1
      have hcnt : stripHitCount 3 (stripEvolve 3 true B0 H0 s).1 h d =
          stripHitCount 3 (stripEvolve 3 false B0 H0' s).1 h d := by
        unfold stripHitCount; congr 1; apply List.filter_congr
        intro m hm; by_cases hmd : m.2 ≤ d
        · simp only [hmd, decide_true, Bool.true_and]; exact hBprev m hm hmd
        · simp [hmd]
      have hany : (stripMoves 3).any (fun m => decide (m.2 ≤ d) && (stripEvolve 3 true B0 H0 s).1 (h - m.1, d - m.2)) =
          (stripMoves 3).any (fun m => decide (m.2 ≤ d) && (stripEvolve 3 false B0 H0' s).1 (h - m.1, d - m.2)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor <;> (rintro ⟨m, hm, hmd, hb⟩; exact ⟨m, hm, hmd, by first | rwa [← hBprev m hm hmd] | rwa [hBprev m hm hmd]⟩)
      constructor
      · simp only [stripEvolve, stripStepB, hall, hcnt]
        by_cases h3 : 3 ≤ d
        · simp only [h3, decide_true, Bool.true_and, hHprev h3]
        · simp [h3]
      · simp only [stripEvolve, stripStepH, hall, hany]
        by_cases h3 : 3 ≤ d
        · simp only [h3, decide_true, Bool.true_and, hHprev h3]
        · simp [h3]
    · -- h ≤ 0 and (s + 1) + d < h + 16 -> no birth can reach (h, d) in EITHER run, and carried H is 0!
      have hnoB : ∀ (w : Bool) (Hinit : ℤ × ℕ → Bool),
          ∀ m ∈ stripMoves 3, m.2 ≤ d → (stripEvolve 3 w B0 Hinit s).1 (h - m.1, d - m.2) = false := by
        intro w Hinit m hm hmd
        cases hv : (stripEvolve 3 w B0 Hinit s).1 (h - m.1, d - m.2) with
        | false => rfl
        | true =>
          exfalso
          have hge := hBge w Hinit s (h - m.1) (d - m.2) hv
          obtain ⟨mb1, _, _⟩ := stripMoves_bounds (Or.inr rfl) hm
          have hdcast : ((d - m.2 : ℕ) : ℤ) = (d : ℤ) - (m.2 : ℤ) := Nat.cast_sub hmd
          have hm1 := abs_le.mp mb1
          rw [hdcast] at hge
          push_cast at hcond
          omega
      have hcnt0 : ∀ (w : Bool) (Hinit : ℤ × ℕ → Bool),
          stripHitCount 3 (stripEvolve 3 w B0 Hinit s).1 h d = 0 := by
        intro w Hinit
        unfold stripHitCount
        have : (stripMoves 3).filter (fun m => decide (m.2 ≤ d) && (stripEvolve 3 w B0 Hinit s).1 (h - m.1, d - m.2)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro m hm ht
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
          rw [hnoB w Hinit m hm ht.1] at ht; exact Bool.noConfusion ht.2
        rw [this]; rfl
      have hany0 : ∀ (w : Bool) (Hinit : ℤ × ℕ → Bool),
          (stripMoves 3).any (fun m => decide (m.2 ≤ d) && (stripEvolve 3 w B0 Hinit s).1 (h - m.1, d - m.2)) = false := by
        intro w Hinit
        rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA; rcases hA with ⟨m, hm, ht⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        rw [hnoB w Hinit m hm ht.1] at ht; exact Bool.noConfusion ht.2
      have hH0_both : ∀ (w : Bool) (Hinit : ℤ × ℕ → Bool),
          (∀ (h' : ℤ) (d' : ℕ), h' ≤ 0 → Hinit (h', d') = false) →
          ∀ u ≤ s, ∀ (d' : ℕ), d' ≤ 14 → (u : ℤ) + (d' : ℤ) < h + 16 →
          (stripEvolve 3 w B0 Hinit u).2 (h, d') = false := by
        intro w Hinit hHz (u : ℕ) hu
        induction u with
        | zero => intro d' _ _; exact hHz h d' (by omega)
        | succ u ihu =>
          intro d' hd' hcu
          simp only [stripEvolve, stripStepH]
          have hnoBu : ∀ m ∈ stripMoves 3, m.2 ≤ d' →
              (stripEvolve 3 w B0 Hinit u).1 (h - m.1, d' - m.2) = false := by
            intro m hm hmd
            cases hv : (stripEvolve 3 w B0 Hinit u).1 (h - m.1, d' - m.2) with
            | false => rfl
            | true =>
              exfalso
              have hge := hBge w Hinit u (h - m.1) (d' - m.2) hv
              obtain ⟨mb1, _, _⟩ := stripMoves_bounds (Or.inr rfl) hm
              have hdcast : ((d' - m.2 : ℕ) : ℤ) = (d' : ℤ) - (m.2 : ℤ) := Nat.cast_sub hmd
              have hm1 := abs_le.mp mb1
              rw [hdcast] at hge; push_cast at hcu; omega
          have hany_u : (stripMoves 3).any (fun m => decide (m.2 ≤ d') && (stripEvolve 3 w B0 Hinit u).1 (h - m.1, d' - m.2)) = false := by
            rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA; rcases hA with ⟨m, hm, ht⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
            rw [hnoBu m hm ht.1] at ht; exact Bool.noConfusion ht.2
          rw [hany_u, Bool.or_false]
          by_cases h3 : 3 ≤ d'
          · have hdcast : ((d' - 3 : ℕ) : ℤ) = (d' : ℤ) - 3 := Nat.cast_sub h3
            have hp0 := ihu (by omega) (d' - 3) (by omega) (by rw [hdcast]; push_cast at hcu; omega)
            simp [h3, hp0]
          · simp [h3]
      constructor
      · simp only [stripEvolve, stripStepB, hcnt0]; simp
      · simp only [stripEvolve, stripStepH, hany0, Bool.or_false]
        by_cases h3 : 3 ≤ d
        · have hdcast : ((d - 3 : ℕ) : ℤ) = (d : ℤ) - 3 := Nat.cast_sub h3
          have hp1 := hH0_both true H0 (fun h' d' hh' => (hH0_zero h' d' hh').1) s le_rfl (d - 3) (by omega)
            (by rw [hdcast]; push_cast at hcond; omega)
          have hp2 := hH0_both false H0' (fun h' d' hh' => (hH0_zero h' d' hh').2) s le_rfl (d - 3) (by omega)
            (by rw [hdcast]; push_cast at hcond; omega)
          simp [h3, hp1, hp2]
        · simp [h3]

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

/-! ### Bitboard evaluator for `stripEvolve` on `h ∈ [-hOff .. hMax - hOff]`, `d ∈ [0..14]` -/

def stripRowMask (wall : Bool) (hOff hMax : ℕ) : ℕ :=
  if wall then
    (((1 <<< (hMax + 1)) - 1) ^^^ ((1 <<< (hOff + 1)) - 1)) ||| (1 <<< (hOff - 1))
  else
    (1 <<< (hMax + 1)) - 1

def stripBitMask (wall : Bool) (hOff hMax : ℕ) : ℕ :=
  let pitch := hMax + 8
  let rmask := stripRowMask wall hOff hMax
  (List.range 15).foldl (fun acc d => acc ||| (rmask <<< (d * pitch))) 0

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
      (decide (d ≤ 14) && decide (ix ≤ hMax) && stripAllowed wall ((ix : ℤ) - (hOff : ℤ))) := by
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
  by_cases hcond : d ≤ 14 ∧ ix ≤ hMax ∧ stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = true
  · simp only [hcond.1, hcond.2.1, hcond.2.2, decide_true, Bool.true_and]
    rw [List.any_eq_true]
    refine ⟨d, List.mem_range.mpr (by omega), ?_⟩
    have hle : d * pitch ≤ d * pitch + ix := Nat.le_add_right _ _
    have hsub : d * pitch + ix - d * pitch = ix := by omega
    rw [decide_eq_true hle, Bool.true_and, hsub, stripRowMask_testBit h1 h2]
    simp [hcond.2.1, hcond.2.2]
  · have hrhs : (decide (d ≤ 14) && decide (ix ≤ hMax) && stripAllowed wall ((ix : ℤ) - (hOff : ℤ))) = false := by
      cases hv : (decide (d ≤ 14) && decide (ix ≤ hMax) && stripAllowed wall ((ix : ℤ) - (hOff : ℤ))) with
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
  (∀ ix d : ℕ, ix ≤ hMax → d ≤ 14 →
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

/-! ### Pure-Nat finite `decide +kernel` certificates: `barrier(2)`, `barrier(3)`, `wall2` -/

def originStripBits (c : ℕ) : ℕ × ℕ :=
  iterStripBits c false 80 200 16 (1 <<< 80, 1 <<< 80)

/-- Extract the 29-bit patch for `side` (`isPos = true` -> +16 -> cols 82..110; `false` -> -16 -> cols 50..78)
    shifted to cols 0..28 in each row of stride `pitch`! -/
def placePatchNat (origH : ℕ) (isPos : Bool) (uIdx pitch : ℕ) : ℕ :=
  let srcBase := if isPos then 82 else 50
  let dstBase := uIdx - 14
  let mask29 := (1 <<< 29) - 1
  (List.range 15).foldl (fun acc d =>
    let rowBits := (origH >>> (d * 208 + srcBase)) &&& mask29
    acc ||| (rowBits <<< (d * pitch + dstBase))) 0

/-- Build initial `(B, H)` from a list of `(uIdx, isPos)` (where `uIdx = u + hOff ≥ 14`). -/
def buildSeedBitsNat (origH : ℕ) (wall : Bool) (hOff hMax : ℕ) (seeds : List (ℕ × Bool)) : ℕ × ℕ :=
  let pitch := hMax + 8
  let mask := stripBitMask wall hOff hMax
  let b := seeds.foldl (fun acc pr => acc ||| (1 <<< pr.1)) 0
  let h := seeds.foldl (fun acc pr => acc ||| placePatchNat origH pr.2 pr.1 pitch) 0
  (b &&& mask, h &&& mask)

/-- `sideCode`: 0 = absent, 1 = neg (-1), 2 = pos (+1). -/
def checkBarrier (c : ℕ) : Bool :=
  let orig := originStripBits c
  let origH := orig.2
  let origOk := orig.1 == ((1 <<< 64) ||| (1 <<< 96))
  let codes : List ℕ := [0, 1, 2]
  let bulkOk := codes.all fun lc =>
    codes.all fun rc =>
      let seeds :=
        (if lc == 0 then [] else [(80, lc == 2)]) ++
        (if rc == 0 then [] else [(112, rc == 2)])
      let st0 := buildSeedBitsNat origH false 80 200 seeds
      let st16 := iterStripBits c false 80 200 16 st0
      let hasL := lc != 0
      let hasR := rc != 0
      let hasMid := hasL != hasR
      -- On h in [0..32] (ix in [80..112]), d in [0..14]:
      let mask33 := (1 <<< 33) - 1
      let okB := (List.range 15).all fun d =>
        let rowB := (st16.1 >>> (d * 208 + 80)) &&& mask33
        rowB == (if hasMid && d == 0 then (1 <<< 16) else 0)
      let okH := if !hasMid then true else
        let wantPos := hasL
        let srcBase := if wantPos then 82 else 50
        let mask29 := (1 <<< 29) - 1
        (List.range 15).all fun d =>
          let gotRow := (st16.2 >>> (d * 208 + 82)) &&& mask29
          let wantRow := (origH >>> (d * 208 + srcBase)) &&& mask29
          gotRow == wantRow
      okB && okH
  -- Shell at T = 256: 16 seeds at ix = 320 - 240 + 32*j = 80 + 32*j, alternating false, true, ...
  let shellSeeds : List (ℕ × Bool) :=
    (List.range 16).map fun j => (80 + 32 * j, j % 2 == 1)
  let sh0 := buildSeedBitsNat origH false 320 640 shellSeeds
  let sh16 := iterStripBits c false 320 640 16 sh0
  let shBOk := sh16.1 == ((1 <<< 64) ||| (1 <<< 576))
  -- Edge deltas (isPosH, |dh|, isPosD, |dd|) for fixed time T:
  -- c=2: (b, -a) for (a,b) in K -> only need dd > 0 since d in {6,7,8} and d+dd > 8!
  -- Wait: for d=6, need dd >= 3 (impossible for c=2 since |a|<=2! Only d=7 (dd=2) and d=8 (dd=1,2)!)
  -- Keep all positive-dd deltas:
  -- c=2: (dh=+1,dd=+2), (dh=-1,dd=+2), (dh=+2,dd=+1), (dh=-2,dd=+1)
  -- c=3: (a+b, a-b) with a-b > 0:
  --   (2,1) -> (3,1); (2,-1) -> (1,3); (1,-2) -> (-1,3); (-1,-2) -> (-3,1)
  let edgeDeltas : List (Bool × ℕ × ℕ) :=
    if c == 2 then
      [(true, 1, 2), (false, 1, 2), (true, 2, 1), (false, 2, 1)]
    else
      [(true, 3, 1), (true, 1, 3), (false, 1, 3), (false, 3, 1)]
  let shCutOk := ([6, 7, 8] : List ℕ).all fun d =>
    let bound : ℕ := if c == 2 then 256 else 256 - d
    (List.range (2 * bound + 1)).all fun i =>
      let ix := 320 - bound + i
      if c == 3 && (d + ix) % 2 != 0 then true else
      edgeDeltas.all fun ed =>
        let (posH, adh, dd) := ed
        let d' := d + dd
        if d' ≤ 8 then true else
        let ix' := if posH then ix + adh else ix - adh
        sh16.2.testBit (d * 648 + ix) || sh16.2.testBit (d' * 648 + ix')
  origOk && bulkOk && shBOk && shCutOk

/-- The 2 wall cases `[(16, -1)]` and `[(16, +1)]` for `c = 3, wall = true`: zero births on `h ∈ [-1..16]`. -/
def checkWallTwo : Bool :=
  let orig3H := (originStripBits 3).2
  let mask18 := (1 <<< 18) - 1
  ([false, true] : List Bool).all fun isPos =>
    let st0 := buildSeedBitsNat orig3H true 80 200 [(96, isPos)]
    let st16 := iterStripBits 3 true 80 200 16 st0
    (List.range 15).all fun d =>
      ((st16.1 >>> (d * 208 + 79)) &&& mask18) == 0

set_option maxHeartbeats 2000000 in
lemma barrier2_verified : checkBarrier 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma barrier3_verified : checkBarrier 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma wallTwo_verified : checkWallTwo = true := by decide +kernel

end BentStripBits


namespace BentTurned

open BentCore BentCorner BentStrip BentStripBits

/-! ### Part 1: Single-seed diagonal strip `S[r]` and `CornerSpec(24, 14)` for turned edges -/

def singleSeedInitB : ℤ × ℕ → Bool :=
  fun p => decide (p = (0, 0))

def singleSeedInitH : ℤ × ℕ → Bool :=
  fun p =>
    if -14 ≤ p.1 ∧ p.1 ≤ 14 ∧ p.2 ≤ 14 then
      (originStripBits 3).2.testBit (p.2 * 208 + (p.1 + 96).toNat)
    else false

def singleSeedStrip (r : ℕ) : (ℤ × ℕ → Bool) × (ℤ × ℕ → Bool) :=
  stripEvolve 3 false singleSeedInitB singleSeedInitH r

def singleSeedBits0 : ℕ × ℕ :=
  buildSeedBitsNat (originStripBits 3).2 false 80 200 [(80, true)]

def traceStripBits (c : ℕ) (wall : Bool) (hOff hMax : ℕ) : ℕ → ℕ × ℕ → List (ℕ × ℕ)
  | 0, st => [st]
  | n + 1, st => st :: traceStripBits c wall hOff hMax n (stepStripBits c wall hOff hMax st)

lemma traceStripBits_getD (c : ℕ) (wall : Bool) (hOff hMax n : ℕ) (st : ℕ × ℕ) (t : ℕ) (ht : t ≤ n) :
    (traceStripBits c wall hOff hMax n st).getD t (0, 0) =
      iterStripBits c wall hOff hMax t st := by
  induction t generalizing n st with
  | zero => cases n <;> rfl
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n => exact ih n (stepStripBits c wall hOff hMax st) (by omega)

/-- `CornerSpec(24, 14)` for turned edges: `a = 2u + X`, `b = 3u + X - Y`, `pitch = 22`. -/
def specTurn : CornerSpec where
  A := 24
  B := 14
  pitch := 22
  v1 := 2
  v2 := 3
  proj := fun p => (-p.1, p.2 - p.1)
  unproj := fun u => (-u.1, u.2 - u.1)
  hBp := by decide
  hv1 := by decide
  hv2 := by decide
  hproj_add := fun p q => by apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  hproj_inv := fun p => by apply Prod.ext <;> dsimp only <;> ring
  hunproj_inv := fun u => by apply Prod.ext <;> dsimp only <;> ring
  hmoves := by
    intro d hd
    simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Pack `S[5]` (on `hOff = 80, hMax = 200, pitch = 208`) into `specTurn` (`A = 24, B = 14, pitch = 22`).
    At `r = 5`: `X = a - 10`, `Y = a + 5 - b`, so `h = X + Y = 2*a - b - 5`, `ix = 2*a + 75 - b`, `d = b`. -/
def packTurn5 (st5 : ℕ × ℕ) : ℕ × ℕ :=
  let pack1 (bits : ℕ) : ℕ :=
    (List.range 25).foldl (fun acc a =>
      (List.range 15).foldl (fun acc2 b =>
        if bits.testBit (b * 208 + (2 * a + 75 - b)) then
          acc2 ||| (1 <<< (a * 22 + b))
        else acc2) acc) 0
  (pack1 st5.1, pack1 st5.2)

def turnKnightNat : List (ℕ × ℕ) :=
  [(4, 3), (3, 4), (1, 4), (0, 3), (0, 1), (1, 0), (3, 0), (4, 1)]

def traceTurnCorner (mask own : ℕ) (moves : List ℕ) : ℕ → ℕ × ℕ → List (ℕ × ℕ)
  | 0, st => [st]
  | n + 1, st => st :: traceTurnCorner mask own moves n (stepCorner mask own moves st)

lemma traceTurnCorner_getD (mask own : ℕ) (moves : List ℕ) (n : ℕ) (st : ℕ × ℕ) (t : ℕ) (ht : t ≤ n) :
    (traceTurnCorner mask own moves n st).getD t (0, 0) =
      iterCorner mask own moves t st := by
  induction t generalizing n st with
  | zero => cases n <;> rfl
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n => exact ih n (stepCorner mask own moves st) (by omega)

def checkTurnedEdges : Bool :=
  let tr5 := traceStripBits 3 false 80 200 5 singleSeedBits0
  let s5 := tr5.getD 5 (0, 0)
  let v5 := packTurn5 s5
  let seq := traceTurnCorner specTurn.mask specTurn.own specTurn.moves 35 v5
  let cycOk := seq.getD 35 (0, 0) == seq.getD 3 (0, 0)
  let markQ (n i d1 d2 u : ℕ) : Bool :=
    if u < 5 then
      let dq := 3 * u + i + d1 - (3 * n + d2)
      let ixq := 80 + i + d1 + d2 - n - 4
      (tr5.getD u (0, 0)).2.testBit (dq * 208 + ixq)
    else
      let k := u - 5
      let phase := if k < 3 then k else 3 + (k - 3) % 32
      let aq := 2 * u + i + d1 - 2 * n - 2
      let bq := 3 * u + i + d1 - 3 * n - d2
      (seq.getD phase (0, 0)).2.testBit (aq * 22 + bq)
  let markP (n i u1 : ℕ) : Bool :=
    if u1 < 5 then
      let dp := 3 * u1 + i - 3 * n
      let ixp := 80 + i - n
      (tr5.getD u1 (0, 0)).2.testBit (dp * 208 + ixp)
    else
      let k := u1 - 5
      let phase := if k < 3 then k else 3 + (k - 3) % 32
      let ap := 2 * u1 + i - 2 * n
      let bp := 3 * u1 + i - 3 * n
      (seq.getD phase (0, 0)).2.testBit (ap * 22 + bp)
  let edgesOk := (List.range 50).all fun n0 =>
    let n := n0 + 1
    (List.range 5).all fun i =>
      if 3 * n ≤ 2 * i then true else
      turnKnightNat.all fun d =>
        if 6 ≤ i + d.1 + 2 * d.2 then true else
        if 3 * n + 6 ≤ 2 * i + 2 * d.1 + d.2 then true else
        let u := (3 * n + 8 + d.2 - i - d.1) / 3
        markQ n i d.1 d.2 u || markP n i (u + 1)
  cycOk && edgesOk

set_option maxHeartbeats 2000000 in
lemma turnedEdges_verified : checkTurnedEdges = true := by decide +kernel

/-! ### Part 2: Soundness of `singleSeedBits0`, `packTurn5`, and `specTurn` -/

lemma placePatchNat_testBit (origH : ℕ) (isPos : Bool) {uIdx pitch d ix : ℕ}
    (hu1 : 14 ≤ uIdx) (hu2 : uIdx + 14 < pitch) (hix : ix < pitch) :
    (placePatchNat origH isPos uIdx pitch).testBit (d * pitch + ix) =
      (decide (d ≤ 14) && decide (uIdx - 14 ≤ ix) && decide (ix ≤ uIdx + 14) &&
       origH.testBit (d * 208 + (if isPos then 82 else 50) + (ix - (uIdx - 14)))) := by
  unfold placePatchNat
  set srcBase := if isPos then 82 else 50
  set dstBase := uIdx - 14
  set mask29 := (1 <<< 29) - 1
  have hfold : ∀ (ls : List ℕ) (init idx : ℕ),
      (ls.foldl (fun acc d' =>
        let rowBits := (origH >>> (d' * 208 + srcBase)) &&& mask29
        acc ||| (rowBits <<< (d' * pitch + dstBase))) init).testBit idx =
      (init.testBit idx || ls.any (fun d' =>
        decide (d' * pitch + dstBase ≤ idx) &&
        ((origH >>> (d' * 208 + srcBase)) &&& mask29).testBit (idx - (d' * pitch + dstBase)))) := by
    intro ls
    induction ls with
    | nil => intro init idx; simp
    | cons d' rest ih =>
      intro init idx
      simp only [List.foldl_cons, List.any_cons]
      rw [ih, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_assoc]
  rw [hfold, Nat.zero_testBit, Bool.false_or]
  have hmask29 : ∀ k, mask29.testBit k = decide (k < 29) := by
    intro k; exact testBit_pow2_sub_one 29 k
  by_cases hc : d ≤ 14 ∧ dstBase ≤ ix ∧ ix ≤ uIdx + 14
  · simp only [hc.1, hc.2.1, hc.2.2, decide_true, Bool.true_and]
    cases hv : origH.testBit (d * 208 + srcBase + (ix - dstBase)) with
    | true =>
      rw [List.any_eq_true]
      refine ⟨d, List.mem_range.mpr (by omega), ?_⟩
      have hle : d * pitch + dstBase ≤ d * pitch + ix := by omega
      have hsub : d * pitch + ix - (d * pitch + dstBase) = ix - dstBase := by omega
      rw [decide_eq_true hle, Bool.true_and, hsub, Nat.testBit_and, Nat.testBit_shiftRight, hmask29]
      simp [hv, show ix - dstBase < 29 by omega]
    | false =>
      rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
      rcases hA with ⟨d', hd', hcond⟩
      rw [List.mem_range] at hd'
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and, Nat.testBit_shiftRight, hmask29] at hcond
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
  · have hrhs : (decide (d ≤ 14) && decide (dstBase ≤ ix) && decide (ix ≤ uIdx + 14) &&
        origH.testBit (d * 208 + srcBase + (ix - dstBase))) = false := by
      cases hval : (decide (d ≤ 14) && decide (dstBase ≤ ix) && decide (ix ≤ uIdx + 14)) with
      | false => simp
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
        exact (hc ⟨hval.1.1, hval.1.2, hval.2⟩).elim
    rw [hrhs, Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
    rcases hA with ⟨d', hd', hcond⟩
    rw [List.mem_range] at hd'
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and, Nat.testBit_shiftRight, hmask29] at hcond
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

lemma singleSeedBits0_matches :
    StripBitMatches false 80 200 singleSeedInitB singleSeedInitH singleSeedBits0 := by
  constructor
  · intro i hi
    unfold singleSeedBits0 buildSeedBitsNat
    simp [Nat.testBit_and, hi]
  · intro ix d hix hd
    have hmt : (stripBitMask false 80 200).testBit (d * 208 + ix) = true := by
      rw [stripBitMask_testBit (by decide) (by decide) (by omega)]
      simp [hd, hix, stripAllowed]
    unfold singleSeedBits0 buildSeedBitsNat
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_or, Nat.testBit_and, hmt, Bool.and_true]
    constructor
    · rw [Nat.testBit_shiftLeft, testBit_one_eq_decide]
      unfold singleSeedInitB
      by_cases h0 : d = 0 ∧ ix = 80
      · rcases h0 with ⟨rfl, rfl⟩; decide
      · have hne1 : ¬ ((d * 208 + ix) = 80) := by omega
        have hne2 : ¬ (((ix : ℤ) - 80, d) = (0, 0)) := by
          intro heq; rcases Prod.mk.inj heq with ⟨hx, hy⟩; exact h0 ⟨hy, by omega⟩
        by_cases hle : 80 ≤ d * 208 + ix
        · have : d * 208 + ix - 80 ≠ 0 := by omega
          simp [hle, this, hne2]
        · simp [hle, hne2]
    · rw [placePatchNat_testBit _ _ (by decide) (by decide) (by omega)]
      unfold singleSeedInitH
      simp only [hd, decide_true, Bool.true_and, ↓reduceIte]
      split_ifs with hcond
      · have h2 : 80 - 14 ≤ ix ∧ ix ≤ 80 + 14 := by omega
        simp only [h2.1, h2.2, decide_true, Bool.true_and]
        congr 1; omega
      · have h2 : (decide (80 - 14 ≤ ix) && decide (ix ≤ 80 + 14)) = false := by
          by_cases ha : 80 - 14 ≤ ix
          · by_cases hb : ix ≤ 80 + 14
            · exfalso; exact hcond ⟨by omega, by omega, trivial⟩
            · simp [hb]
          · simp [ha]
        rw [h2, Bool.false_and]

lemma singleSeedBits_matches :
    ∀ r ≤ 5, StripBitMatches false 80 200 (singleSeedStrip r).1 (singleSeedStrip r).2
      (iterStripBits 3 false 80 200 r singleSeedBits0) := by
  intro r hr
  induction r with
  | zero => exact singleSeedBits0_matches
  | succ r ih =>
    have hiter : iterStripBits 3 false 80 200 (r + 1) singleSeedBits0 =
        stepStripBits 3 false 80 200 (iterStripBits 3 false 80 200 r singleSeedBits0) := by
      have := iterStripBits_add 3 false 80 200 r 1 singleSeedBits0
      simpa [iterStripBits] using this
    rw [hiter]
    apply stepStripBits_sound (Or.inr rfl) false (by decide) (by decide) (by decide) (ih (by omega))
    intro h d hb
    obtain ⟨u, hu, _, h2⟩ := strip_B_reach (Or.inr rfl) false singleSeedInitB singleSeedInitH
      (fun x => x = 0) (fun h' d' hb' => by
        unfold singleSeedInitB at hb'; rw [decide_eq_true_eq] at hb'
        rcases Prod.mk.inj hb' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) r h d hb
    subst hu
    simp only [sub_zero] at h2
    rw [abs_le] at h2
    omega

/-- 2D view of `singleSeedStrip r` in coordinates `(X, Y)` relative to `(-Q, 2Q)`. -/
def ss2DB (r : ℕ) (p : Cell) : Bool :=
  let d : ℤ := 3 * (r : ℤ) + p.1 - p.2
  if 0 ≤ d ∧ d ≤ 14 then (singleSeedStrip r).1 (p.1 + p.2, d.toNat) else false

def ss2DH (r : ℕ) (p : Cell) : Bool :=
  let d : ℤ := 3 * (r : ℤ) + p.1 - p.2
  if 0 ≤ d ∧ d ≤ 14 then (singleSeedStrip r).2 (p.1 + p.2, d.toNat) else false

lemma ss2DB_ge_neg_2r (r : ℕ) (p : Cell) (hb : ss2DB r p = true) : -2 * (r : ℤ) ≤ p.1 := by
  unfold ss2DB at hb
  by_cases hd : 0 ≤ 3 * (r : ℤ) + p.1 - p.2 ∧ 3 * (r : ℤ) + p.1 - p.2 ≤ 14
  · simp only [hd, and_self, ↓reduceIte] at hb
    obtain ⟨u, hu, h1, _⟩ := strip_B_reach (Or.inr rfl) false singleSeedInitB singleSeedInitH
      (fun x => x = 0) (fun h' d' hb' => by
        unfold singleSeedInitB at hb'; rw [decide_eq_true_eq] at hb'
        rcases Prod.mk.inj hb' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) r _ _ hb
    subst hu
    simp only [sub_zero] at h1
    have hneg := neg_le_abs (p.1 + p.2)
    have hcast : ((3 * (r : ℤ) + p.1 - p.2).toNat : ℤ) = 3 * (r : ℤ) + p.1 - p.2 := by omega
    rw [hcast] at h1
    omega
  · simp only [hd, ↓reduceIte] at hb; exact Bool.noConfusion hb

lemma ss2DH_ge_neg_2r {r : ℕ} (hr : 5 ≤ r) (p : Cell) (hh : ss2DH r p = true) :
    -2 * (r : ℤ) ≤ p.1 := by
  have hrec : ∀ s h d, d ≤ 14 → (singleSeedStrip s).2 (h, d) = true →
      (3 * s ≤ d ∧ singleSeedInitH (h, d - 3 * s) = true) ∨
      ∃ w < s, ∃ m ∈ stripMoves 3, 3 * (s - 1 - w) + m.2 ≤ d ∧
        (singleSeedStrip w).1 (h - m.1, d - 3 * (s - 1 - w) - m.2) = true := by
    intro s
    induction s with
    | zero => intro h d _ hh0; left; exact ⟨Nat.zero_le _, by simpa [singleSeedStrip, stripEvolve] using hh0⟩
    | succ s ih =>
      intro h d hd hhs
      simp only [singleSeedStrip, stripEvolve, stripStepH, stripAllowed, Bool.not_false, Bool.true_or,
        Bool.and_true, hd, decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, List.any_eq_true] at hhs
      rcases hhs with ⟨h3, hp⟩ | ⟨m, hm, hmd, hbm⟩
      · rcases ih h (d - 3) (by omega) hp with ⟨h3s, h0⟩ | ⟨w, hw, m, hm, hle, hbw⟩
        · left; refine ⟨by omega, ?_⟩
          have : d - 3 - 3 * s = d - 3 * (s + 1) := by omega
          rwa [← this]
        · right; refine ⟨w, by omega, m, hm, by omega, ?_⟩
          have : d - 3 - 3 * (s - 1 - w) - m.2 = d - 3 * (s + 1 - 1 - w) - m.2 := by omega
          rwa [← this]
      · right; refine ⟨s, Nat.lt_succ_self s, m, hm, by simp; omega, ?_⟩
        simpa [singleSeedStrip] using hbm
  unfold ss2DH at hh
  by_cases hd : 0 ≤ 3 * (r : ℤ) + p.1 - p.2 ∧ 3 * (r : ℤ) + p.1 - p.2 ≤ 14
  · simp only [hd, and_self, ↓reduceIte] at hh
    set d : ℕ := (3 * (r : ℤ) + p.1 - p.2).toNat
    have hdz : (d : ℤ) = 3 * (r : ℤ) + p.1 - p.2 := by unfold d; omega
    have hd14 : d ≤ 14 := by omega
    rcases hrec r (p.1 + p.2) d hd14 hh with ⟨h3r, _⟩ | ⟨w, hw, m, hm, hle, hbw⟩
    · omega
    · obtain ⟨u, hu, h1, _⟩ := strip_B_reach (Or.inr rfl) false singleSeedInitB singleSeedInitH
        (fun x => x = 0) (fun h' d' hb' => by
          unfold singleSeedInitB at hb'; rw [decide_eq_true_eq] at hb'
          rcases Prod.mk.inj hb' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) w _ _ hbw
      subst hu
      simp only [sub_zero] at h1
      obtain ⟨mb1, _, _⟩ := stripMoves_bounds (Or.inr rfl) hm
      have hm1 := abs_le.mp mb1
      have hneg := neg_le_abs (p.1 + p.2 - m.1)
      have hdsub : ((d - 3 * (r - 1 - w) - m.2 : ℕ) : ℤ) =
          (d : ℤ) - 3 * ((r - 1 - w : ℕ) : ℤ) - (m.2 : ℤ) := by omega
      rw [hdsub] at h1
      omega
  · simp only [hd, ↓reduceIte] at hh; exact Bool.noConfusion hh

def knightListC3 : List Cell :=
  [(1, -2), (2, -1), (-1, -2), (2, 1), (-2, -1), (1, 2), (-2, 1), (-1, 2)]

lemma knightListC3_perm : knightListC3.Perm knightList := by decide

lemma any_cons_eq {α β : Type} (f : α → Bool) (g : β → Bool) {a : α} {b : β}
    {la : List α} {lb : List β} (h1 : f a = g b) (h2 : la.any f = lb.any g) :
    (a :: la).any f = (b :: lb).any g := by
  simp only [List.any_cons, h1, h2]

lemma ss2D_step_eq (r : ℕ) (p : Cell) (hd1 : 0 ≤ 3 * ((r + 1 : ℕ) : ℤ) + p.1 - p.2)
    (hd2 : 3 * ((r + 1 : ℕ) : ℤ) + p.1 - p.2 ≤ 14) :
    ss2DB (r + 1) p = stepB (ss2DB r) (ss2DH r) p ∧
    ss2DH (r + 1) p = stepH (ss2DB r) (ss2DH r) p := by
  set d : ℕ := (3 * ((r + 1 : ℕ) : ℤ) + p.1 - p.2).toNat
  have hdz : (d : ℤ) = 3 * ((r + 1 : ℕ) : ℤ) + p.1 - p.2 := by unfold d; omega
  have hd14 : d ≤ 14 := by omega
  have hnbr : ∀ (k : Cell) (dh : ℤ) (dd : ℕ),
      dh = -(k.1 + k.2) → (dd : ℤ) = 3 - k.1 + k.2 →
      ss2DB r (p + k) = (decide (dd ≤ d) && (singleSeedStrip r).1 (p.1 + p.2 - dh, d - dd)) := by
    intro k dh dd hdh hdd
    unfold ss2DB
    simp only [Prod.fst_add, Prod.snd_add]
    have hdq : 3 * (r : ℤ) + (p.1 + k.1) - (p.2 + k.2) = (d : ℤ) - (dd : ℤ) := by push_cast at hdz; omega
    rw [hdq]
    by_cases hle : dd ≤ d
    · have h0 : 0 ≤ (d : ℤ) - (dd : ℤ) ∧ (d : ℤ) - (dd : ℤ) ≤ 14 := by omega
      simp only [h0, and_self, ↓reduceIte, hle, decide_true, Bool.true_and]
      apply congrArg (singleSeedStrip r).1; apply Prod.ext <;> omega
    · have hneg : ¬ (0 ≤ (d : ℤ) - (dd : ℤ) ∧ (d : ℤ) - (dd : ℤ) ≤ 14) := by omega
      simp only [hneg, ↓reduceIte, hle, decide_false, Bool.false_and]
  have hprev : ss2DH r p = (decide (3 ≤ d) && (singleSeedStrip r).2 (p.1 + p.2, d - 3)) := by
    unfold ss2DH
    have hdp : 3 * (r : ℤ) + p.1 - p.2 = (d : ℤ) - 3 := by push_cast at hdz; omega
    rw [hdp]
    by_cases h3 : 3 ≤ d
    · have h0 : 0 ≤ (d : ℤ) - 3 ∧ (d : ℤ) - 3 ≤ 14 := by omega
      simp only [h0, and_self, ↓reduceIte, h3, decide_true, Bool.true_and]
      apply congrArg (singleSeedStrip r).2; apply Prod.ext <;> omega
    · have hneg : ¬ (0 ≤ (d : ℤ) - 3 ∧ (d : ℤ) - 3 ≤ 14) := by omega
      simp only [hneg, ↓reduceIte, h3, decide_false, Bool.false_and]
  set f : Cell → Bool := fun k => ss2DB r (p + k)
  set g : ℤ × ℕ → Bool := fun m => decide (m.2 ≤ d) && (singleSeedStrip r).1 (p.1 + p.2 - m.1, d - m.2)
  have hcnt : hitCount (ss2DB r) p = stripHitCount 3 (singleSeedStrip r).1 (p.1 + p.2) d := by
    unfold hitCount stripHitCount
    rw [← (knightListC3_perm.filter f).length_eq]
    unfold knightListC3 stripMoves
    simp only [show ¬(3 = 2) by decide, ↓reduceIte]
    exact filter_cons_length_eq f g (hnbr (1, -2) 1 0 rfl rfl) <|
      filter_cons_length_eq f g (hnbr (2, -1) (-1) 0 rfl rfl) <|
      filter_cons_length_eq f g (hnbr (-1, -2) 3 2 rfl rfl) <|
      filter_cons_length_eq f g (hnbr (2, 1) (-3) 2 rfl rfl) <|
      filter_cons_length_eq f g (hnbr (-2, -1) 3 4 rfl rfl) <|
      filter_cons_length_eq f g (hnbr (1, 2) (-3) 4 rfl rfl) <|
      filter_cons_length_eq f g (hnbr (-2, 1) 1 6 rfl rfl) <|
      filter_cons_length_eq f g (hnbr (-1, 2) (-1) 6 rfl rfl) rfl
  have hany : knightList.any f = (stripMoves 3).any g := by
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
    unfold knightListC3 stripMoves
    simp only [show ¬(3 = 2) by decide, ↓reduceIte]
    exact any_cons_eq f g (hnbr (1, -2) 1 0 rfl rfl) <|
      any_cons_eq f g (hnbr (2, -1) (-1) 0 rfl rfl) <|
      any_cons_eq f g (hnbr (-1, -2) 3 2 rfl rfl) <|
      any_cons_eq f g (hnbr (2, 1) (-3) 2 rfl rfl) <|
      any_cons_eq f g (hnbr (-2, -1) 3 4 rfl rfl) <|
      any_cons_eq f g (hnbr (1, 2) (-3) 4 rfl rfl) <|
      any_cons_eq f g (hnbr (-2, 1) 1 6 rfl rfl) <|
      any_cons_eq f g (hnbr (-1, 2) (-1) 6 rfl rfl) rfl
  constructor
  · have hlhs : ss2DB (r + 1) p = (singleSeedStrip (r + 1)).1 (p.1 + p.2, d) := by
      unfold ss2DB; simp only [hd1, hd2, and_self, ↓reduceIte]; rfl
    rw [hlhs]; unfold stepB; rw [hprev, hcnt]
    simp only [singleSeedStrip, stripEvolve, stripStepB, stripAllowed, Bool.not_false, Bool.true_or,
      Bool.and_true, hd14, decide_true, Bool.true_and]
    rfl
  · have hlhs : ss2DH (r + 1) p = (singleSeedStrip (r + 1)).2 (p.1 + p.2, d) := by
      unfold ss2DH; simp only [hd1, hd2, and_self, ↓reduceIte]; rfl
    rw [hlhs]; unfold stepH; rw [hprev]
    have hany' : knightList.any (fun d => ss2DB r (p + d)) = (stripMoves 3).any g := hany
    rw [hany']
    simp only [singleSeedStrip, stripEvolve, stripStepH, stripAllowed, Bool.not_false, Bool.true_or,
      Bool.and_true, hd14, decide_true, Bool.true_and, g]

lemma packTurn5_bit (bits idx : ℕ) :
    ((List.range 25).foldl (fun acc a =>
      (List.range 15).foldl (fun acc2 b =>
        if bits.testBit (b * 208 + (2 * a + 75 - b)) then
          acc2 ||| (1 <<< (a * 22 + b))
        else acc2) acc) 0).testBit idx =
    (List.range 25).any (fun a =>
      (List.range 15).any (fun b =>
        bits.testBit (b * 208 + (2 * a + 75 - b)) && decide (idx = a * 22 + b))) := by
  have hinner : ∀ (a : ℕ) (ls : List ℕ) (init : ℕ),
      (ls.foldl (fun acc2 b =>
        if bits.testBit (b * 208 + (2 * a + 75 - b)) then
          acc2 ||| (1 <<< (a * 22 + b))
        else acc2) init).testBit idx =
      (init.testBit idx || ls.any (fun b =>
        bits.testBit (b * 208 + (2 * a + 75 - b)) && decide (idx = a * 22 + b))) := by
    intro a ls
    induction ls with
    | nil => intro init; simp
    | cons b rest ih =>
      intro init
      simp only [List.foldl_cons, List.any_cons]
      rw [ih]
      cases hv : bits.testBit (b * 208 + (2 * a + 75 - b)) with
      | false => simp
      | true =>
        simp only [↓reduceIte, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_one_eq_decide]
        have hbit : (decide (a * 22 + b ≤ idx) && decide (idx - (a * 22 + b) = 0)) =
            decide (idx = a * 22 + b) := by
          by_cases he : idx = a * 22 + b
          · subst he; simp
          · by_cases hle : a * 22 + b ≤ idx
            · have : idx - (a * 22 + b) ≠ 0 := by omega
              simp [he, hle, this]
            · simp [he, hle]
        rw [hbit, Bool.or_assoc]
  have houter : ∀ (la : List ℕ) (init : ℕ),
      (la.foldl (fun acc a =>
        (List.range 15).foldl (fun acc2 b =>
          if bits.testBit (b * 208 + (2 * a + 75 - b)) then
            acc2 ||| (1 <<< (a * 22 + b))
          else acc2) acc) init).testBit idx =
      (init.testBit idx || la.any (fun a =>
        (List.range 15).any (fun b =>
          bits.testBit (b * 208 + (2 * a + 75 - b)) && decide (idx = a * 22 + b)))) := by
    intro la
    induction la with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons, List.any_cons]
      rw [ih, hinner, Bool.or_assoc]
  rw [houter, Nat.zero_testBit, Bool.false_or]

lemma packTurn5_matches :
    specTurn.Matches 5 (ss2DB 5) (ss2DH 5)
      (packTurn5 (iterStripBits 3 false 80 200 5 singleSeedBits0)) := by
  have hm5 := singleSeedBits_matches 5 le_rfl
  set st5 := iterStripBits 3 false 80 200 5 singleSeedBits0
  have hclean : ∀ (bits i : ℕ), specTurn.mask.testBit i = false →
      ((List.range 25).foldl (fun acc a =>
        (List.range 15).foldl (fun acc2 b =>
          if bits.testBit (b * 208 + (2 * a + 75 - b)) then
            acc2 ||| (1 <<< (a * 22 + b))
          else acc2) acc) 0).testBit i = false := by
    intro bits i hi
    rw [packTurn5_bit, Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
    rcases hA with ⟨a, ha, h2⟩; rw [List.mem_range] at ha
    rw [List.any_eq_true] at h2; rcases h2 with ⟨b, hb, hcond⟩; rw [List.mem_range] at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hmt : specTurn.mask.testBit i = true := by
      rw [hcond.2]; unfold CornerSpec.mask; dsimp only [specTurn]
      rw [mkMask_testBit (by decide) (by omega)]
      exact decide_eq_true ⟨by omega, by omega⟩
    rw [hmt] at hi; exact Bool.noConfusion hi
  have hval : ∀ (bits a b : ℕ), a ≤ 24 → b ≤ 14 →
      ((List.range 25).foldl (fun acc a' =>
        (List.range 15).foldl (fun acc2 b' =>
          if bits.testBit (b' * 208 + (2 * a' + 75 - b')) then
            acc2 ||| (1 <<< (a' * 22 + b'))
          else acc2) acc) 0).testBit (a * 22 + b) =
      bits.testBit (b * 208 + (2 * a + 75 - b)) := by
    intro bits a b ha hb
    rw [packTurn5_bit]
    cases hv : bits.testBit (b * 208 + (2 * a + 75 - b)) with
    | true =>
      rw [List.any_eq_true]
      refine ⟨a, List.mem_range.mpr (by omega), List.any_eq_true.mpr ⟨b, List.mem_range.mpr (by omega), ?_⟩⟩
      simp only [hv, Bool.true_and, decide_true]
    | false =>
      rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
      rcases hA with ⟨a', ha', h2⟩; rw [List.mem_range] at ha'
      rw [List.any_eq_true] at h2; rcases h2 with ⟨b', hb', hcond⟩; rw [List.mem_range] at hb'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have heqa : a' = a := by omega
      have heqb : b' = b := by omega
      subst a'; subst b'
      rw [hv] at hcond; exact Bool.noConfusion hcond.1
  constructor
  · intro i hi; exact ⟨hclean st5.1 i hi, hclean st5.2 i hi⟩
  · intro a b ha hb
    have ha24 : a ≤ 24 := ha
    have hb14 : b ≤ 14 := hb
    have hcell : specTurn.cellAt 5 a b = ((a : ℤ) - 10, 5 + (a : ℤ) - (b : ℤ)) := by
      unfold CornerSpec.cellAt specTurn; apply Prod.ext <;> dsimp only <;> ring
    have hix_le : 2 * a + 75 - b ≤ 200 := by omega
    have hm_at := hm5.2 (2 * a + 75 - b) b hix_le hb14
    have hh_eq : ((2 * a + 75 - b : ℕ) : ℤ) - ((80 : ℕ) : ℤ) = ((a : ℤ) - 10) + (5 + (a : ℤ) - (b : ℤ)) := by omega
    have hd_eq : 3 * ((5 : ℕ) : ℤ) + ((a : ℤ) - 10) - (5 + (a : ℤ) - (b : ℤ)) = (b : ℤ) := by push_cast; ring
    have hpitch : specTurn.pitch = 22 := rfl
    constructor
    · rw [hpitch]; dsimp only [packTurn5]
      rw [hval st5.1 a b ha24 hb14, hm_at.1, hh_eq, hcell]
      unfold ss2DB; dsimp only; rw [hd_eq]; simp [hb14]
    · rw [hpitch]; dsimp only [packTurn5]
      rw [hval st5.2 a b ha24 hb14, hm_at.2, hh_eq, hcell]
      unfold ss2DH; dsimp only; rw [hd_eq]; simp [hb14]

lemma specTurn_matches_ge5 :
    ∀ r ≥ 5,
      let v5 := packTurn5 (iterStripBits 3 false 80 200 5 singleSeedBits0)
      specTurn.Matches r (ss2DB r) (ss2DH r)
        (iterCorner specTurn.mask specTurn.own specTurn.moves (r - 5) v5) := by
  intro r hr
  obtain ⟨k, rfl⟩ : ∃ k, r = 5 + k := ⟨r - 5, by omega⟩
  clear hr
  simp only [Nat.add_sub_cancel_left]
  induction k with
  | zero => exact packTurn5_matches
  | succ k ih =>
    have hiter : iterCorner specTurn.mask specTurn.own specTurn.moves (k + 1)
        (packTurn5 (iterStripBits 3 false 80 200 5 singleSeedBits0)) =
      stepCorner specTurn.mask specTurn.own specTurn.moves
        (iterCorner specTurn.mask specTurn.own specTurn.moves k
          (packTurn5 (iterStripBits 3 false 80 200 5 singleSeedBits0))) := by
      have := iterCorner_add specTurn.mask specTurn.own specTurn.moves k 1
        (packTurn5 (iterStripBits 3 false 80 200 5 singleSeedBits0))
      simpa [iterCorner] using this
    rw [hiter, ← Nat.add_assoc]
    have hstep := specTurn.step_sound ih
      (fun a b ha hb d hd hlt => by
        cases hv : ss2DB (5 + k) (specTurn.cellAt (5 + k + 1) a b + (-d)) with
        | false => rfl
        | true =>
          exfalso
          have hge := ss2DB_ge_neg_2r (5 + k) _ hv
          have hd_ok : 0 ≤ 3 * ((5 + k : ℕ) : ℤ) + (specTurn.cellAt (5 + k + 1) a b + (-d)).1 -
              (specTurn.cellAt (5 + k + 1) a b + (-d)).2 := by
            unfold ss2DB at hv
            by_cases hc : 0 ≤ 3 * ((5 + k : ℕ) : ℤ) + (specTurn.cellAt (5 + k + 1) a b + (-d)).1 -
                (specTurn.cellAt (5 + k + 1) a b + (-d)).2 ∧
                3 * ((5 + k : ℕ) : ℤ) + (specTurn.cellAt (5 + k + 1) a b + (-d)).1 -
                (specTurn.cellAt (5 + k + 1) a b + (-d)).2 ≤ 14
            · exact hc.1
            · simp only [hc, ↓reduceIte] at hv; exact Bool.noConfusion hv
          have hdm := specTurn.hmoves d hd
          unfold CornerSpec.cellAt at hge hd_ok
          dsimp only [specTurn] at hge hd_ok hlt hdm
          simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at hge hd_ok
          push_cast at hge hd_ok
          omega)
      (fun a b ha hb hlt => by
        cases hv : ss2DH (5 + k) (specTurn.cellAt (5 + k + 1) a b) with
        | false => rfl
        | true =>
          exfalso
          have hge := ss2DH_ge_neg_2r (by omega) _ hv
          have hd_ok : 0 ≤ 3 * ((5 + k : ℕ) : ℤ) + (specTurn.cellAt (5 + k + 1) a b).1 -
              (specTurn.cellAt (5 + k + 1) a b).2 := by
            unfold ss2DH at hv
            by_cases hc : 0 ≤ 3 * ((5 + k : ℕ) : ℤ) + (specTurn.cellAt (5 + k + 1) a b).1 -
                (specTurn.cellAt (5 + k + 1) a b).2 ∧
                3 * ((5 + k : ℕ) : ℤ) + (specTurn.cellAt (5 + k + 1) a b).1 -
                (specTurn.cellAt (5 + k + 1) a b).2 ≤ 14
            · exact hc.1
            · simp only [hc, ↓reduceIte] at hv; exact Bool.noConfusion hv
          unfold CornerSpec.cellAt at hge hd_ok
          dsimp only [specTurn] at hge hd_ok hlt
          push_cast at hge hd_ok
          omega)
    refine ⟨hstep.1, fun a b ha hb => ?_⟩
    have hm := hstep.2 a b ha hb
    have hd_eq : 3 * ((5 + k + 1 : ℕ) : ℤ) + (specTurn.cellAt (5 + k + 1) a b).1 -
        (specTurn.cellAt (5 + k + 1) a b).2 = (b : ℤ) := by
      unfold CornerSpec.cellAt specTurn; dsimp only; push_cast; ring
    have hb14 : b ≤ 14 := hb
    have hse := ss2D_step_eq (5 + k) (specTurn.cellAt (5 + k + 1) a b) (by rw [hd_eq]; omega) (by rw [hd_eq]; omega)
    rw [hse.1, hse.2]
    exact hm

lemma turn_cycle_eq :
    let v5 := packTurn5 (iterStripBits 3 false 80 200 5 singleSeedBits0)
    iterCorner specTurn.mask specTurn.own specTurn.moves 35 v5 =
      iterCorner specTurn.mask specTurn.own specTurn.moves 3 v5 := by
  have hv := turnedEdges_verified
  unfold checkTurnedEdges at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  have hc := hv.1
  rw [traceStripBits_getD 3 false 80 200 5 singleSeedBits0 5 le_rfl] at hc
  rw [traceTurnCorner_getD _ _ _ 35 _ 35 le_rfl, traceTurnCorner_getD _ _ _ 35 _ 3 (by decide)] at hc
  exact hc

lemma mem_turnKnightNat {d : Cell} (hd : d ∈ knightList) :
    ((d.1 + 2).toNat, (d.2 + 2).toNat) ∈ turnKnightNat := by
  simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Main turned-edge certificate: for every `n ≥ 1`, `i ≤ 4` with `2*i < 3*n`, and `d ∈ knightList`
    such that `q = p + d` (`p = (i - 2*n, n)`) has `X_q + 2*Y_q < 0` and `2*X_q + Y_q < 0`,
    setting `u = (3*n + 8 + d.2 - i - d.1).toNat / 3` (actually `(Y_q - X_q + 8).toNat / 3`),
    either `q` is marked in `singleSeedStrip u` or `p` is marked in `singleSeedStrip (u + 1)`! -/
lemma turned_edge_ok {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ 4) (hni : 2 * i < 3 * n)
    {d : Cell} (hd : d ∈ knightList)
    (hq1 : ((i : ℤ) - 2 * (n : ℤ) + d.1) + 2 * ((n : ℤ) + d.2) < 0)
    (hq2 : 2 * ((i : ℤ) - 2 * (n : ℤ) + d.1) + ((n : ℤ) + d.2) < 0) :
    let p : Cell := ((i : ℤ) - 2 * (n : ℤ), (n : ℤ))
    let q : Cell := p + d
    let u : ℕ := (q.2 - q.1 + 8).toNat / 3
    ss2DH u q = true ∨ ss2DH (u + 1) p = true := by
  intro p q u
  have hd_bnd := knight_delta hd
  have hdx := abs_le.mp hd_bnd.1
  have hdy := abs_le.mp hd_bnd.2.1
  set d1 : ℕ := (d.1 + 2).toNat
  set d2 : ℕ := (d.2 + 2).toNat
  have hd1z : (d1 : ℤ) = d.1 + 2 := by unfold d1; omega
  have hd2z : (d2 : ℤ) = d.2 + 2 := by unfold d2; omega
  have hd_nat : (d1, d2) ∈ turnKnightNat := mem_turnKnightNat hd
  have hq1_nat : ¬ (6 ≤ i + d1 + 2 * d2) := by omega
  have hq2_nat : ¬ (3 * n + 6 ≤ 2 * i + 2 * d1 + d2) := by omega
  have hu_eq : u = (3 * n + 8 + d2 - i - d1) / 3 := by
    unfold u q p; simp only [Prod.fst_add, Prod.snd_add]; omega
  -- Helper: connect `seq.getD phase` to `ss2DH r cell` for `r ≥ 5`!
  set v5 := packTurn5 (iterStripBits 3 false 80 200 5 singleSeedBits0)
  set seq := traceTurnCorner specTurn.mask specTurn.own specTurn.moves 35 v5
  have hseq_eval : ∀ (r : ℕ) (cell : Cell), 5 ≤ r →
      let a : ℤ := 2 * (r : ℤ) + cell.1
      let b : ℤ := 3 * (r : ℤ) + cell.1 - cell.2
      0 ≤ a → a ≤ 24 → 0 ≤ b → b ≤ 14 →
      let k := r - 5
      let phase := if k < 3 then k else 3 + (k - 3) % 32
      (seq.getD phase (0, 0)).2.testBit (a.toNat * 22 + b.toNat) = ss2DH r cell := by
    intro r cell hr a b ha0 ha24 hb0 hb14 k phase
    have hph_le : phase ≤ 35 := by unfold phase; split_ifs <;> omega
    have hper_eq : iterCorner specTurn.mask specTurn.own specTurn.moves k v5 =
        iterCorner specTurn.mask specTurn.own specTurn.moves phase v5 := by
      unfold phase
      split_ifs with hk3
      · rfl
      · exact iterCorner_periodic (by decide) (by simpa [Nat.add_comm] using turn_cycle_eq) k (by omega)
    have hm := (specTurn_matches_ge5 r hr).2 a.toNat b.toNat
      (by dsimp only [specTurn]; omega) (by dsimp only [specTurn]; omega)
    have hpitch : specTurn.pitch = 22 := rfl
    rw [hpitch] at hm
    have hcell : specTurn.cellAt r a.toNat b.toNat = cell := by
      unfold CornerSpec.cellAt specTurn
      have haz : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
      have hbz : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
      rw [haz, hbz]
      unfold a b
      apply Prod.ext <;> dsimp only <;> ring
    rw [hcell] at hm
    have htr : seq.getD phase (0, 0) = iterCorner specTurn.mask specTurn.own specTurn.moves phase v5 :=
      traceTurnCorner_getD specTurn.mask specTurn.own specTurn.moves 35 v5 phase hph_le
    rw [htr, ← hper_eq]
    exact hm.2
  -- Pick representative `n' ∈ [1..50]`
  set n' : ℕ := if n ≤ 50 then n else 19 + (n - 19) % 32
  have hn'1 : 1 ≤ n' := by unfold n'; split_ifs <;> omega
  have hn'50 : n' ≤ 50 := by unfold n'; split_ifs <;> omega
  have hn'ni : ¬ (3 * n' ≤ 2 * i) := by unfold n'; split_ifs <;> omega
  have hn'q2 : ¬ (3 * n' + 6 ≤ 2 * i + 2 * d1 + d2) := by unfold n'; split_ifs <;> omega
  have hv := turnedEdges_verified
  unfold checkTurnedEdges at hv
  simp only [Bool.and_eq_true] at hv
  have hedges := hv.2
  have h1 := List.all_eq_true.mp hedges (n' - 1) (List.mem_range.mpr (by omega))
  have hn'sub : n' - 1 + 1 = n' := by omega
  rw [hn'sub] at h1
  have h2 := List.all_eq_true.mp h1 i (List.mem_range.mpr (by omega))
  simp only [hn'ni, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 (d1, d2) hd_nat
  simp only [hq1_nat, hn'q2, ↓reduceIte, Bool.or_eq_true] at h3
  rw [traceStripBits_getD 3 false 80 200 5 singleSeedBits0 5 le_rfl] at h3
  set u' : ℕ := (3 * n' + 8 + d2 - i - d1) / 3
  -- Notice: `u - n = u' - n'`!
  have hun_eq : (u : ℤ) - (n : ℤ) = (u' : ℤ) - (n' : ℤ) := by
    rw [hu_eq]; unfold u'
    have h1' : (3 * n + 8 + d2 - i - d1) / 3 = n + (8 + d2 - i - d1) / 3 := by omega
    have h2' : (3 * n' + 8 + d2 - i - d1) / 3 = n' + (8 + d2 - i - d1) / 3 := by omega
    omega
  have hu_ge_n : n ≤ u := by rw [hu_eq]; omega
  have hu_le_n3 : u ≤ n + 3 := by rw [hu_eq]; omega
  have hu'_ge_n' : n' ≤ u' := by unfold u'; omega
  have hn'_props : n' ≤ n ∧ (n ≤ 50 → n' = n) ∧ (50 < n → 19 ≤ n' ∧ (n - n') % 32 = 0) := by
    unfold n'; split_ifs <;> omega
  rcases h3 with hqBit | hpBit
  · left
    by_cases hlt5 : u' < 5
    · have hn_eq : n' = n := by
        by_cases h50 : n ≤ 50
        · exact hn'_props.2.1 h50
        · have := (hn'_props.2.2 (by omega)).1; omega
      have hu_eq' : u' = u := by unfold u'; rw [hn_eq, hu_eq]
      simp only [hlt5, ↓reduceIte] at hqBit
      rw [traceStripBits_getD 3 false 80 200 5 singleSeedBits0 u' (by omega)] at hqBit
      have hm := singleSeedBits_matches u' (by omega)
      have hixq_le : 80 + i + d1 + d2 - n' - 4 ≤ 200 := by omega
      have hdq_le : 3 * u' + i + d1 - (3 * n' + d2) ≤ 14 := by unfold u'; omega
      rw [(hm.2 _ _ hixq_le hdq_le).2] at hqBit
      unfold ss2DH
      have hdq_z : 3 * (u : ℤ) + q.1 - q.2 = ((3 * u' + i + d1 - (3 * n' + d2) : ℕ) : ℤ) := by
        unfold q p; simp only [Prod.fst_add, Prod.snd_add]; omega
      have hhq_z : q.1 + q.2 = ((80 + i + d1 + d2 - n' - 4 : ℕ) : ℤ) - 80 := by
        unfold q p; simp only [Prod.fst_add, Prod.snd_add]; omega
      have hdq_rng : 0 ≤ 3 * (u : ℤ) + q.1 - q.2 ∧ 3 * (u : ℤ) + q.1 - q.2 ≤ 14 := by omega
      simp only [hdq_rng, and_self, ↓reduceIte]
      rw [hhq_z, hdq_z, Int.toNat_natCast, ← hu_eq']
      exact hqBit
    · simp only [hlt5, ↓reduceIte] at hqBit
      have hu5 : 5 ≤ u := by omega
      have hph_eq : (if u' - 5 < 3 then u' - 5 else 3 + (u' - 5 - 3) % 32) =
          (if u - 5 < 3 then u - 5 else 3 + (u - 5 - 3) % 32) := by
        by_cases h50 : n ≤ 50
        · have heqn : n' = n := hn'_props.2.1 h50
          have hequ : u' = u := by omega
          rw [hequ]
        · have ⟨h19, hmod⟩ := hn'_props.2.2 (by omega)
          have hu'19 : 19 ≤ u' := by omega
          have hu19 : 19 ≤ u := by omega
          have a1 : ¬ (u' - 5 < 3) := by omega
          have a2 : ¬ (u - 5 < 3) := by omega
          simp only [a1, a2, ↓reduceIte]
          omega
      have ha_z : 2 * (u : ℤ) + q.1 = ((2 * u' + i + d1 - 2 * n' - 2 : ℕ) : ℤ) := by
        unfold q p; simp only [Prod.fst_add]; omega
      have hb_z : 3 * (u : ℤ) + q.1 - q.2 = ((3 * u' + i + d1 - 3 * n' - d2 : ℕ) : ℤ) := by
        unfold q p; simp only [Prod.fst_add, Prod.snd_add]; omega
      have hev := hseq_eval u q hu5 (by omega) (by omega) (by omega) (by unfold u' at hb_z; omega)
      dsimp only at hev
      rw [ha_z, hb_z, Int.toNat_natCast, Int.toNat_natCast] at hev
      rw [← hph_eq] at hev
      rw [← hev]
      exact hqBit
  · right
    by_cases hlt5 : u' + 1 < 5
    · have hn_eq : n' = n := by
        by_cases h50 : n ≤ 50
        · exact hn'_props.2.1 h50
        · have := (hn'_props.2.2 (by omega)).1; omega
      have hu_eq' : u' = u := by unfold u'; rw [hn_eq, hu_eq]
      simp only [hlt5, ↓reduceIte] at hpBit
      rw [traceStripBits_getD 3 false 80 200 5 singleSeedBits0 (u' + 1) (by omega)] at hpBit
      have hm := singleSeedBits_matches (u' + 1) (by omega)
      have hixp_le : 80 + i - n' ≤ 200 := by omega
      have hdp_le : 3 * (u' + 1) + i - 3 * n' ≤ 14 := by unfold u'; omega
      rw [(hm.2 _ _ hixp_le hdp_le).2] at hpBit
      unfold ss2DH
      have hdp_z : 3 * ((u + 1 : ℕ) : ℤ) + p.1 - p.2 = ((3 * (u' + 1) + i - 3 * n' : ℕ) : ℤ) := by
        unfold p; dsimp only; omega
      have hhp_z : p.1 + p.2 = ((80 + i - n' : ℕ) : ℤ) - 80 := by
        unfold p; dsimp only; omega
      have hdp_rng : 0 ≤ 3 * ((u + 1 : ℕ) : ℤ) + p.1 - p.2 ∧ 3 * ((u + 1 : ℕ) : ℤ) + p.1 - p.2 ≤ 14 := by omega
      simp only [hdp_rng, and_self, ↓reduceIte]
      rw [hhp_z, hdp_z, Int.toNat_natCast, ← hu_eq']
      exact hpBit
    · simp only [hlt5, ↓reduceIte] at hpBit
      have hu5 : 5 ≤ u + 1 := by omega
      have hph_eq : (if u' + 1 - 5 < 3 then u' + 1 - 5 else 3 + (u' + 1 - 5 - 3) % 32) =
          (if u + 1 - 5 < 3 then u + 1 - 5 else 3 + (u + 1 - 5 - 3) % 32) := by
        by_cases h50 : n ≤ 50
        · have heqn : n' = n := hn'_props.2.1 h50
          have hequ : u' = u := by omega
          rw [hequ]
        · have ⟨h19, hmod⟩ := hn'_props.2.2 (by omega)
          have hu'19 : 19 ≤ u' := by omega
          have hu19 : 19 ≤ u := by omega
          have a1 : ¬ (u' + 1 - 5 < 3) := by omega
          have a2 : ¬ (u + 1 - 5 < 3) := by omega
          simp only [a1, a2, ↓reduceIte]
          omega
      have ha_z : 2 * ((u + 1 : ℕ) : ℤ) + p.1 = ((2 * (u' + 1) + i - 2 * n' : ℕ) : ℤ) := by
        unfold p; dsimp only; omega
      have hb_z : 3 * ((u + 1 : ℕ) : ℤ) + p.1 - p.2 = ((3 * (u' + 1) + i - 3 * n' : ℕ) : ℤ) := by
        unfold p; dsimp only; omega
      have hev := hseq_eval (u + 1) p hu5 (by omega) (by omega) (by omega) (by unfold u' at hb_z; omega)
      dsimp only at hev
      rw [ha_z, hb_z, Int.toNat_natCast, Int.toNat_natCast] at hev
      rw [← hph_eq] at hev
      rw [← hev]
      exact hpBit

end BentTurned


namespace BentExterior

open BentCore BentCorner BentStrip BentStripBits BentBox BentTurned

/-! ### Part 1: D4 Symmetries of `baseBH` -/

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

lemma baseBH_ny (t : ℕ) (x y : ℤ) :
    (baseBH t).1 (x, -y) = (baseBH t).1 (x, y) ∧ (baseBH t).2 (x, -y) = (baseBH t).2 (x, y) :=
  baseBH_symm (fun p => (p.1, -p.2)) (by simp)
    (fun _ _ => Prod.ext rfl (by simp only [Prod.snd_add]; ring))
    (fun ⟨a, b⟩ ⟨c, d⟩ h => by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h1 (by omega))
    (by decide) t (x, y)

/-! ### Part 2: Exact bridge between `stripEvolve c false` and `baseBH` (`c = 2` and `c = 3`) -/

def stripOrigin : ℤ × ℕ → Bool := fun p => decide (p = (0, 0))

def baseStripB (c : ℕ) (t : ℕ) (p : ℤ × ℕ) : Bool :=
  if c = 2 then
    decide (p.2 ≤ 14) && (baseBH t).1 (2 * (t : ℤ) - (p.2 : ℤ), p.1)
  else
    decide (p.2 ≤ 14) && decide ((p.1 + (p.2 : ℤ) - 3 * (t : ℤ)) % 2 = 0) &&
      (baseBH t).1 ((p.1 + (p.2 : ℤ) - 3 * (t : ℤ)) / 2, (p.1 - (p.2 : ℤ) + 3 * (t : ℤ)) / 2)

def baseStripH (c : ℕ) (t : ℕ) (p : ℤ × ℕ) : Bool :=
  if c = 2 then
    decide (p.2 ≤ 14) && (baseBH t).2 (2 * (t : ℤ) - (p.2 : ℤ), p.1)
  else
    decide (p.2 ≤ 14) && decide ((p.1 + (p.2 : ℤ) - 3 * (t : ℤ)) % 2 = 0) &&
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
      · have hfalse : (decide (d ≤ 14) && decide ((h + (d : ℤ)) % 2 = 0) &&
            decide (((h + (d : ℤ)) / 2, (h - (d : ℤ)) / 2) = (0, 0))) = false := by
          cases h1 : decide (d ≤ 14) <;> cases h2 : decide ((h + (d : ℤ)) % 2 = 0)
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
    by_cases hd14 : d ≤ 14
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
          · have hd14' : d - dd ≤ 14 := by omega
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
          · have hd14' : d - 2 ≤ 14 := by omega
            simp only [h2, hd14', decide_true, Bool.true_and]
            apply congrArg (baseBH t).2; unfold cell; apply Prod.ext <;> dsimp only <;> push_cast <;> omega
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
            · have hd14' : d - dd ≤ 14 := by omega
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
            · have hd14' : d - 3 ≤ 14 := by omega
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

/-! ### Part 3: Block-16 Patch Calculus, Tight Causal Cone, and Pascal Parity -/

def patchH (c : ℕ) (isPos : Bool) (h : ℤ) (d : ℕ) : Bool :=
  if -14 ≤ h ∧ h ≤ 14 ∧ d ≤ 14 then
    (originStripBits c).2.testBit (d * 208 + (h + if isPos then 96 else 64).toNat)
  else false

lemma originStripBits_matches {c : ℕ} (hc : c = 2 ∨ c = 3) :
    ∀ s ≤ 16, StripBitMatches false 80 200
      (stripEvolve c false stripOrigin stripOrigin s).1
      (stripEvolve c false stripOrigin stripOrigin s).2
      (iterStripBits c false 80 200 s (1 <<< 80, 1 <<< 80)) := by
  intro s hs
  induction s with
  | zero =>
    constructor
    · intro i hi
      have hne : i ≠ 80 := by
        rintro rfl
        have hm : (stripBitMask false 80 200).testBit 80 = true := by
          have := stripBitMask_testBit (wall := false) (hOff := 80) (hMax := 200) (d := 0) (ix := 80)
            (by decide) (by decide) (by decide)
          simpa [stripAllowed] using this
        rw [hm] at hi; exact Bool.noConfusion hi
      have h0 : (1 <<< 80).testBit i = false := by
        rw [Nat.testBit_shiftLeft, testBit_one_eq_decide]
        by_cases hle : 80 ≤ i
        · have : i - 80 ≠ 0 := by omega
          simp [hle, this]
        · simp [hle]
      exact ⟨h0, h0⟩
    · intro ix d hix hd
      have heq : (1 <<< 80).testBit (d * 208 + ix) = stripOrigin ((ix : ℤ) - 80, d) := by
        rw [Nat.testBit_shiftLeft, testBit_one_eq_decide]; unfold stripOrigin
        by_cases h0 : d = 0 ∧ ix = 80
        · rcases h0 with ⟨rfl, rfl⟩; decide
        · have hne1 : d * 208 + ix ≠ 80 := by omega
          have hne2 : ((ix : ℤ) - 80, d) ≠ (0, 0) := by
            intro h; rcases Prod.mk.inj h with ⟨hx, hy⟩; exact h0 ⟨hy, by omega⟩
          by_cases hle : 80 ≤ d * 208 + ix
          · have : d * 208 + ix - 80 ≠ 0 := by omega
            simp [hle, this, hne2]
          · simp [hle, hne2]
      exact ⟨heq, heq⟩
  | succ s ih =>
    have hiter : iterStripBits c false 80 200 (s + 1) (1 <<< 80, 1 <<< 80) =
        stepStripBits c false 80 200 (iterStripBits c false 80 200 s (1 <<< 80, 1 <<< 80)) := by
      have := iterStripBits_add c false 80 200 s 1 (1 <<< 80, 1 <<< 80)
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
    (h1 : 14 ≤ hOff) (h2 : hOff ≤ hMax) (h3 : 28 ≤ hMax)
    (seeds : List (ℕ × Bool))
    (hseeds : ∀ pr ∈ seeds, 14 ≤ pr.1 ∧ pr.1 + 14 ≤ hMax)
    (hsep : ∀ p1 ∈ seeds, ∀ p2 ∈ seeds, p1 ≠ p2 → (p1.1 : ℤ) + 29 ≤ (p2.1 : ℤ) ∨ (p2.1 : ℤ) + 29 ≤ (p1.1 : ℤ))
    (B0 H0 : ℤ × ℕ → Bool)
    (hB0 : ∀ ix d, ix ≤ hMax → d ≤ 14 → stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = true →
      B0 ((ix : ℤ) - (hOff : ℤ), d) = (decide (d = 0) && seeds.any (fun pr => decide (pr.1 = ix))))
    (hH0 : ∀ ix d, ix ≤ hMax → d ≤ 14 → stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = true →
      H0 ((ix : ℤ) - (hOff : ℤ), d) =
        seeds.any (fun pr => patchH c pr.2 ((ix : ℤ) - (pr.1 : ℤ)) d))
    (hBwall : ∀ ix d, ix ≤ hMax → d ≤ 14 → stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = false →
      B0 ((ix : ℤ) - (hOff : ℤ), d) = false)
    (hHwall : ∀ ix d, ix ≤ hMax → d ≤ 14 → stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = false →
      H0 ((ix : ℤ) - (hOff : ℤ), d) = false) :
    StripBitMatches wall hOff hMax B0 H0 (buildSeedBitsNat (originStripBits c).2 wall hOff hMax seeds) := by
  clear hsep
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
          (∀ pr ∈ ls, 14 ≤ pr.1 ∧ pr.1 + 14 ≤ hMax) →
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
          have hpat : (decide (d ≤ 14) && decide (pr.1 - 14 ≤ ix) && decide (ix ≤ pr.1 + 14) &&
              (originStripBits c).2.testBit (d * 208 + (if pr.2 then 82 else 50) + (ix - (pr.1 - 14)))) =
              patchH c pr.2 ((ix : ℤ) - (pr.1 : ℤ)) d := by
            unfold patchH
            by_cases hwin : -14 ≤ (ix : ℤ) - (pr.1 : ℤ) ∧ (ix : ℤ) - (pr.1 : ℤ) ≤ 14
            · have h1' : pr.1 - 14 ≤ ix ∧ ix ≤ pr.1 + 14 := by omega
              simp only [hd, hwin.1, hwin.2, h1'.1, h1'.2, and_self, decide_true, Bool.true_and, ↓reduceIte]
              congr 1; cases pr.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
            · have h2' : ¬ (pr.1 - 14 ≤ ix ∧ ix ≤ pr.1 + 14) := by omega
              have hcond : ¬ (-14 ≤ (ix : ℤ) - (pr.1 : ℤ) ∧ (ix : ℤ) - (pr.1 : ℤ) ≤ 14 ∧ d ≤ 14) := by omega
              rw [if_neg hcond]
              by_cases ha : pr.1 - 14 ≤ ix <;> by_cases hb : ix ≤ pr.1 + 14 <;> simp_all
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

/-- Tight causal cone for 16-step block propagation on `[0, 32] × [0..14]`.
    Seeds of `(B, H)` outside `{0, 32}` (i.e. `≤ -32` or `≥ 64`) cannot affect `(B', H')` on `[0, 32] × [0..14]`! -/
lemma strip_block_two_seed_local {c : ℕ} (hc : c = 2 ∨ c = 3)
    (B0 H0 B0' H0' : ℤ × ℕ → Bool)
    (hB0' : ∀ (h : ℤ) (d : ℕ), B0' (h, d) = true → d = 0 ∧ (h = 0 ∨ h = 32))
    (hBeq : ∀ (h : ℤ) (d : ℕ), d ≤ 14 → -30 + (d : ℤ) ≤ h → h ≤ 62 - (d : ℤ) → B0 (h, d) = B0' (h, d))
    (hHeq : ∀ (h : ℤ) (d : ℕ), d ≤ 14 → -17 ≤ h → h ≤ 49 → H0 (h, d) = H0' (h, d)) :
    ∀ (s : ℕ), s ≤ 16 → ∀ (h : ℤ) (d : ℕ), d ≤ 14 →
      -30 + (s : ℤ) + (d : ℤ) ≤ h → h ≤ 62 - (s : ℤ) - (d : ℤ) →
      (stripEvolve c false B0 H0 s).1 (h, d) = (stripEvolve c false B0' H0' s).1 (h, d) ∧
      ((d < c * s ∨ (-17 ≤ h ∧ h ≤ 49)) →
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
          obtain ⟨u, hu, _, hu2⟩ := strip_B_reach hc false B0' H0' (fun x => x = 0 ∨ x = 32) hB0' s _ _ hm.2.2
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
              have hle14 : (c : ℤ) * ((s + 1 : ℕ) : ℤ) ≤ 14 := by push_cast; rcases hc with rfl | rfl <;> omega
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

/-- Unpack `bulkOk` from `barrier2_verified` / `barrier3_verified` for a two-seed configuration on `{0, 32}`! -/
lemma strip_two_seed_16 {c : ℕ} (hc : c = 2 ∨ c = 3) (lc rc : ℕ) (hlc : lc ≤ 2) (hrc : rc ≤ 2) :
    let B0 : ℤ × ℕ → Bool := fun p =>
      decide (p.2 = 0) && ((decide (lc ≠ 0) && decide (p.1 = 0)) || (decide (rc ≠ 0) && decide (p.1 = 32)))
    let H0 : ℤ × ℕ → Bool := fun p =>
      (decide (lc ≠ 0) && patchH c (decide (lc = 2)) p.1 p.2) ||
      (decide (rc ≠ 0) && patchH c (decide (rc = 2)) (p.1 - 32) p.2)
    let st16 := stripEvolve c false B0 H0 16
    let hasMid : Bool := xor (decide (lc ≠ 0)) (decide (rc ≠ 0))
    (∀ h : ℤ, 0 ≤ h → h ≤ 32 → ∀ d ≤ 14,
      st16.1 (h, d) = (hasMid && decide (d = 0) && decide (h = 16))) ∧
    (hasMid = true → ∀ u : ℤ, -14 ≤ u → u ≤ 14 → ∀ d ≤ 14,
      st16.2 (16 + u, d) = patchH c (decide (lc ≠ 0)) u d) := by
  intro B0 H0 st16 hasMid
  have hbar : checkBarrier c = true := by
    rcases hc with rfl | rfl
    · exact barrier2_verified
    · exact barrier3_verified
  unfold checkBarrier at hbar
  simp only [Bool.and_eq_true] at hbar
  have hbulk := hbar.1.1.2
  have hlc_mem : lc ∈ ([0, 1, 2] : List ℕ) := by interval_cases lc <;> decide
  have hrc_mem : rc ∈ ([0, 1, 2] : List ℕ) := by interval_cases rc <;> decide
  have h1 := List.all_eq_true.mp hbulk lc hlc_mem
  have h2 := List.all_eq_true.mp h1 rc hrc_mem
  simp only [Bool.and_eq_true] at h2
  clear hbar hbulk h1
  set seeds : List (ℕ × Bool) :=
    (if (lc == 0) = true then [] else [(80, lc == 2)]) ++
    (if (rc == 0) = true then [] else [(112, rc == 2)])
  set st0 := buildSeedBitsNat (originStripBits c).2 false 80 200 seeds
  have hm0 : StripBitMatches false 80 200 B0 H0 st0 := by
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
      · have heq : ((ix : ℤ) - 80 - 32) = (ix : ℤ) - 112 := by ring
        rw [heq]; rfl
      · rfl
      · have heq : ((ix : ℤ) - 80 - 32) = (ix : ℤ) - 112 := by ring
        rw [heq]; rfl
    · intro _ _ _ _ hall; simp [stripAllowed] at hall
    · intro _ _ _ _ hall; simp [stripAllowed] at hall
  have hm16 : StripBitMatches false 80 200 st16.1 st16.2 (iterStripBits c false 80 200 16 st0) := by
    have hstep : ∀ s ≤ 16, StripBitMatches false 80 200
        (stripEvolve c false B0 H0 s).1 (stripEvolve c false B0 H0 s).2
        (iterStripBits c false 80 200 s st0) := by
      intro s hs
      induction s with
      | zero => exact hm0
      | succ s ih =>
        have hiter : iterStripBits c false 80 200 (s + 1) st0 =
            stepStripBits c false 80 200 (iterStripBits c false 80 200 s st0) := by
          have := iterStripBits_add c false 80 200 s 1 st0; simpa [iterStripBits] using this
        rw [hiter]
        apply stepStripBits_sound hc false (by decide) (by decide) (by decide) (ih (by omega))
        intro h d hb
        obtain ⟨u, hu, _, h2'⟩ := strip_B_reach hc false B0 H0 (fun x => x = 0 ∨ x = 32)
          (fun h' d' hb' => by
            unfold B0 at hb'
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb'
            exact ⟨hb'.1, hb'.2.imp (fun h => h.2) (fun h => h.2)⟩) s h d hb
        rw [abs_le] at h2'
        rcases hc with rfl | rfl <;> rcases hu with rfl | rfl <;> omega
    exact hstep 16 le_rfl
  have hmid_eq : ((lc != 0) != (rc != 0)) = hasMid := by
    have hlc' : lc = 0 ∨ lc = 1 ∨ lc = 2 := by omega
    have hrc' : rc = 0 ∨ rc = 1 ∨ rc = 2 := by omega
    unfold hasMid
    rcases hlc' with rfl | rfl | rfl <;> rcases hrc' with rfl | rfl | rfl <;> decide
  constructor
  · intro h hh1 hh2 d hd
    have hd_ok := List.all_eq_true.mp h2.1 d (List.mem_range.mpr (by omega))
    rw [beq_iff_eq] at hd_ok
    set ix : ℕ := (h + 80).toNat
    have hix_le : ix ≤ 200 := by unfold ix; omega
    have hix_sub : ix - 80 < 33 := by unfold ix; omega
    have hbit := congrArg (fun n => n.testBit (ix - 80)) hd_ok
    rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_pow2_sub_one, decide_eq_true hix_sub, Bool.and_true] at hbit
    have hidx : d * 208 + 80 + (ix - 80) = d * 208 + ix := by unfold ix; omega
    rw [hidx, (hm16.2 ix d hix_le hd).1] at hbit
    have hh_eq : (ix : ℤ) - ((80 : ℕ) : ℤ) = h := by unfold ix; omega
    rw [hh_eq] at hbit
    rw [hbit, hmid_eq]
    by_cases hcond : hasMid = true ∧ d = 0
    · rcases hcond with ⟨hm, rfl⟩
      simp only [hm, beq_self_eq_true, and_self, ↓reduceIte, decide_true, Bool.true_and]
      rw [Nat.testBit_shiftLeft, testBit_one_eq_decide]
      by_cases h16 : h = 16
      · subst h16; have : ix - 80 = 16 := by unfold ix; omega
        rw [this]; decide
      · have hne : ix - 80 ≠ 16 := by unfold ix; omega
        by_cases hle : 16 ≤ ix - 80
        · have : ix - 80 - 16 ≠ 0 := by omega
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
    set off : ℕ := (u + 14).toNat
    have hoff29 : off < 29 := by unfold off; omega
    have hbit := congrArg (fun n => n.testBit off) hd_ok
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        testBit_pow2_sub_one, decide_eq_true hoff29, Bool.and_true, Bool.and_true] at hbit
    set ix : ℕ := 82 + off
    have hix_le : ix ≤ 200 := by unfold ix; omega
    have hidx1 : d * 208 + 82 + off = d * 208 + ix := by unfold ix; omega
    rw [hidx1, (hm16.2 ix d hix_le hd).2] at hbit
    have hh_eq : (ix : ℤ) - ((80 : ℕ) : ℤ) = 16 + u := by unfold ix off; omega
    rw [hh_eq] at hbit
    rw [hbit]
    unfold patchH
    simp only [hu1, hu2, hd, and_self, ↓reduceIte]
    have hpos_eq : (lc != 0) = decide (lc ≠ 0) := by by_cases h : lc = 0 <;> simp [h]
    rw [hpos_eq]
    congr 1
    cases decide (lc ≠ 0) <;> (simp only [↓reduceIte, Bool.false_eq_true]; unfold off; omega)

/-! ### Part 4: Signature Evolution & Pascal Mod 2 at `m = 2^r` and `m = 2^r - 1` -/

def SigMatches (c : ℕ) (m : ℕ) (sig : ℤ → ℕ) (B H : ℤ × ℕ → Bool) : Prop :=
  (∀ k, sig k ≤ 2) ∧
  (∀ k, sig k ≠ 0 → (k - (m : ℤ)) % 2 = 0) ∧
  (∀ h d, B (h, d) = true ↔ d = 0 ∧ ∃ k : ℤ, h = 16 * k ∧ sig k ≠ 0) ∧
  (∀ k : ℤ, sig k ≠ 0 → ∀ u d, -14 ≤ u → u ≤ 14 → d ≤ 14 →
    H (16 * k + u, d) = patchH c (decide (sig k = 2)) u d)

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

def pascalActive (m : ℕ) (k : ℤ) : Bool := decide (pascalSig m k ≠ 0)

lemma pascalActive_succ (m : ℕ) (k : ℤ) :
    pascalActive (m + 1) k = xor (pascalActive m (k - 1)) (pascalActive m (k + 1)) := by
  unfold pascalActive
  rw [pascalSig_succ]
  unfold nextSig
  by_cases h1 : pascalSig m (k - 1) = 0 <;> by_cases h2 : pascalSig m (k + 1) = 0 <;> simp [h1, h2]

lemma pascalActive_add_pow2 (r : ℕ) :
    ∀ m k, pascalActive (m + 2 ^ r) k = xor (pascalActive m (k - 2 ^ r)) (pascalActive m (k + 2 ^ r)) := by
  induction r with
  | zero =>
    intro m k; simp only [pow_zero]; exact pascalActive_succ m k
  | succ r ih =>
    intro m k
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    have hpowz : (2 : ℤ) ^ (r + 1) = (2 : ℤ) ^ r + (2 : ℤ) ^ r := by ring
    rw [hpow, ← Nat.add_assoc, ih, ih, ih]
    have e1 : k - (2 : ℤ) ^ r - (2 : ℤ) ^ r = k - (2 : ℤ) ^ (r + 1) := by rw [hpowz]; ring
    have e2 : k - (2 : ℤ) ^ r + (2 : ℤ) ^ r = k := by ring
    have e3 : k + (2 : ℤ) ^ r - (2 : ℤ) ^ r = k := by ring
    have e4 : k + (2 : ℤ) ^ r + (2 : ℤ) ^ r = k + (2 : ℤ) ^ (r + 1) := by rw [hpowz]; ring
    rw [e1, e2, e3, e4]
    cases pascalActive m (k - 2 ^ (r + 1)) <;> cases pascalActive m k <;> cases pascalActive m (k + 2 ^ (r + 1)) <;> rfl

lemma pascalSig_supp (m : ℕ) (k : ℤ) (h : pascalSig m k ≠ 0) :
    -(m : ℤ) ≤ k ∧ k ≤ (m : ℤ) ∧ (k - (m : ℤ)) % 2 = 0 := by
  induction m generalizing k with
  | zero =>
    unfold pascalSig at h
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk] at h
  | succ m ih =>
    rw [pascalSig_succ] at h
    unfold nextSig at h
    by_cases h1 : pascalSig m (k - 1) ≠ 0 ∧ pascalSig m (k + 1) = 0
    · have := ih (k - 1) h1.1; push_cast; omega
    · by_cases h2 : pascalSig m (k - 1) = 0 ∧ pascalSig m (k + 1) ≠ 0
      · have := ih (k + 1) h2.2; push_cast; omega
      · simp [h1, h2] at h

lemma pascalSig_pow2 (r : ℕ) (k : ℤ) :
    pascalSig (2 ^ r) k =
      if r = 0 then (if k = -1 then 1 else if k = 1 then 2 else 0)
      else if k = -(2 : ℤ) ^ r then 1
      else if k = (2 : ℤ) ^ r then 2
      else 0 := by
  cases r with
  | zero => simp [pascalSig]
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hact := pascalActive_add_pow2 (r + 1) 0 k
    simp only [Nat.zero_add] at hact
    have ha0 : ∀ x : ℤ, pascalActive 0 x = decide (x = 0) := by
      intro x; unfold pascalActive pascalSig; by_cases hx : x = 0 <;> simp [hx]
    rw [ha0, ha0] at hact
    have hpos : (2 : ℤ) ^ (r + 1) > 0 := by positivity
    by_cases hl : k = -(2 : ℤ) ^ (r + 1)
    · subst hl
      have heq : 2 ^ (r + 1) = (2 ^ (r + 1) - 1) + 1 := by
        have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow; omega
      rw [heq, pascalSig_succ]; unfold nextSig
      have hleft : pascalSig (2 ^ (r + 1) - 1) (-(2 : ℤ) ^ (r + 1) - 1) = 0 := by
        by_contra hne
        have := (pascalSig_supp _ _ hne).1
        have hcast : ((2 ^ (r + 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (r + 1) - 1 := by
          rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
        rw [hcast] at this; omega
      have hact_l : pascalActive (2 ^ (r + 1)) (-(2 : ℤ) ^ (r + 1)) = true := by
        rw [hact]
        have a1 : ¬ (-(2 : ℤ) ^ (r + 1) - (2 : ℤ) ^ (r + 1) = 0) := by omega
        have a2 : -(2 : ℤ) ^ (r + 1) + (2 : ℤ) ^ (r + 1) = 0 := by ring
        simp [a1, a2]
      have hne : pascalSig (2 ^ (r + 1)) (-(2 : ℤ) ^ (r + 1)) ≠ 0 := by
        unfold pascalActive at hact_l; exact of_decide_eq_true hact_l
      rw [heq, pascalSig_succ] at hne; unfold nextSig at hne
      have hright : pascalSig (2 ^ (r + 1) - 1) (-(2 : ℤ) ^ (r + 1) + 1) ≠ 0 := by
        intro hr; simp [hleft, hr] at hne
      simp [hleft, hright]
    · by_cases hr : k = (2 : ℤ) ^ (r + 1)
      · subst hr
        have heq : 2 ^ (r + 1) = (2 ^ (r + 1) - 1) + 1 := by
          have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow; omega
        rw [heq, pascalSig_succ]; unfold nextSig
        have hright : pascalSig (2 ^ (r + 1) - 1) ((2 : ℤ) ^ (r + 1) + 1) = 0 := by
          by_contra hne
          have := (pascalSig_supp _ _ hne).2.1
          have hcast : ((2 ^ (r + 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (r + 1) - 1 := by
            rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
          rw [hcast] at this; omega
        have hact_r : pascalActive (2 ^ (r + 1)) ((2 : ℤ) ^ (r + 1)) = true := by
          rw [hact]
          have a1 : (2 : ℤ) ^ (r + 1) - (2 : ℤ) ^ (r + 1) = 0 := by ring
          have a2 : ¬ ((2 : ℤ) ^ (r + 1) + (2 : ℤ) ^ (r + 1) = 0) := by omega
          simp [a1, a2]
        have hne : pascalSig (2 ^ (r + 1)) ((2 : ℤ) ^ (r + 1)) ≠ 0 := by
          unfold pascalActive at hact_r; exact of_decide_eq_true hact_r
        rw [heq, pascalSig_succ] at hne; unfold nextSig at hne
        have hleft : pascalSig (2 ^ (r + 1) - 1) ((2 : ℤ) ^ (r + 1) - 1) ≠ 0 := by
          intro hl'; simp [hl', hright] at hne
        simp [hleft, hright, hl]
      · simp only [hl, hr, ↓reduceIte]
        have a1 : ¬ (k - (2 : ℤ) ^ (r + 1) = 0) := by omega
        have a2 : ¬ (k + (2 : ℤ) ^ (r + 1) = 0) := by omega
        simp only [a1, a2, decide_false, Bool.xor_self] at hact
        unfold pascalActive at hact
        exact of_decide_eq_false hact |> not_not.mp

lemma pascalSig_split_pow2 {r : ℕ} (hr : 1 ≤ r) :
    ∀ s < 2 ^ r, 1 ≤ s → ∀ k : ℤ,
      pascalSig (2 ^ r + s) k =
        if k < 0 then pascalSig s (k + (2 : ℤ) ^ r)
        else if 0 < k then pascalSig s (k - (2 : ℤ) ^ r)
        else 0 := by
  intro s hs hs1
  induction s with
  | zero => omega
  | succ s ih =>
    intro k
    by_cases hs0 : s = 0
    · subst hs0
      rw [pascalSig_succ]
      unfold nextSig
      have hp := pascalSig_pow2 r
      have hr0 : r ≠ 0 := by omega
      have h2ge : (2 : ℤ) ≤ (2 : ℤ) ^ r := by
        have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
        exact_mod_cast this
      simp only [hp, hr0, ↓reduceIte]
      unfold pascalSig
      split_ifs <;> omega
    · have ihs := ih (by omega) (by omega)
      have heq : 2 ^ r + (s + 1) = (2 ^ r + s) + 1 := by omega
      simp only [heq, pascalSig_succ]
      unfold nextSig
      have hsupp := fun x => pascalSig_supp s x
      have hlt : (s : ℤ) + 1 < (2 : ℤ) ^ r := by exact_mod_cast hs
      by_cases hneg : k < 0
      · simp only [hneg, ↓reduceIte]
        have hl : pascalSig (2 ^ r + s) (k - 1) = pascalSig s (k - 1 + (2 : ℤ) ^ r) := by
          rw [ihs (k - 1)]; simp [show k - 1 < 0 by omega]
        have hr' : pascalSig (2 ^ r + s) (k + 1) = pascalSig s (k + 1 + (2 : ℤ) ^ r) := by
          rw [ihs (k + 1)]
          by_cases hk1 : k + 1 < 0
          · simp [hk1]
          · have hk_eq : k + 1 = 0 := by omega
            simp only [hk1, ↓reduceIte, show ¬ (0 < k + 1) by omega]
            symm; by_contra hne
            have := (hsupp _ hne).2.1; omega
        rw [hl, hr']
        have e1 : k - 1 + (2 : ℤ) ^ r = k + (2 : ℤ) ^ r - 1 := by ring
        have e2 : k + 1 + (2 : ℤ) ^ r = k + (2 : ℤ) ^ r + 1 := by ring
        rw [e1, e2]
      · by_cases hpos : 0 < k
        · simp only [hneg, hpos, ↓reduceIte]
          have hr' : pascalSig (2 ^ r + s) (k + 1) = pascalSig s (k + 1 - (2 : ℤ) ^ r) := by
            rw [ihs (k + 1)]; simp [show ¬ (k + 1 < 0) by omega, show 0 < k + 1 by omega]
          have hl : pascalSig (2 ^ r + s) (k - 1) = pascalSig s (k - 1 - (2 : ℤ) ^ r) := by
            rw [ihs (k - 1)]
            by_cases hk1 : 0 < k - 1
            · simp only [show ¬ (k - 1 < 0) by omega, hk1, ↓reduceIte]
            · have hk_eq : k - 1 = 0 := by omega
              simp only [show ¬ (k - 1 < 0) by omega, hk1, ↓reduceIte]
              symm; by_contra hne
              have := (hsupp _ hne).1; omega
          rw [hl, hr']
          have e1 : k - 1 - (2 : ℤ) ^ r = k - (2 : ℤ) ^ r - 1 := by ring
          have e2 : k + 1 - (2 : ℤ) ^ r = k - (2 : ℤ) ^ r + 1 := by ring
          rw [e1, e2]
        · have hk0 : k = 0 := by omega
          subst hk0
          simp only [lt_irrefl, ↓reduceIte]
          have hl : pascalSig (2 ^ r + s) (-1) = 0 := by
            rw [ihs (-1)]; simp only [show (-1 : ℤ) < 0 by decide, ↓reduceIte]
            by_contra hne; have := (hsupp _ hne).2.1; omega
          have hr' : pascalSig (2 ^ r + s) 1 = 0 := by
            rw [ihs 1]; simp only [show ¬((1 : ℤ) < 0) by decide, show (0 : ℤ) < 1 by decide, ↓reduceIte]
            by_contra hne; have := (hsupp _ hne).1; omega
          simp [hl, hr']

/-- Exact formula for `pascalSig (2^r - 1)` for all `r ≥ 1`:
    alternating `1, 2, 1, 2, ...` on all odd integers in `[-(2^r - 1), 2^r - 1]`! -/
lemma pascalSig_pow2_sub_one : ∀ r ≥ 1, ∀ k : ℤ,
    pascalSig (2 ^ r - 1) k =
      if -(2 : ℤ) ^ r < k ∧ k < (2 : ℤ) ^ r ∧ k % 2 ≠ 0 then
        if (k + (2 : ℤ) ^ r - 1) % 4 = 0 then 1 else 2
      else 0 := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    intro k
    by_cases hr0 : r = 0
    · subst hr0
      change pascalSig 1 k = if -(2 : ℤ) < k ∧ k < 2 ∧ k % 2 ≠ 0 then if (k + 2 - 1) % 4 = 0 then 1 else 2 else 0
      unfold pascalSig
      by_cases h1 : k = -1
      · subst h1; decide
      · by_cases h2 : k = 1
        · subst h2; decide
        · have hnot : ¬ (-(2 : ℤ) < k ∧ k < 2 ∧ k % 2 ≠ 0) := by omega
          rw [if_neg h1, if_neg h2, if_neg hnot]
    · have hr1 : 1 ≤ r := by omega
      have hsplit := pascalSig_split_pow2 hr1 (2 ^ r - 1)
        (by have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega)
        (by have : 2 ≤ 2 ^ r := by calc 2 = 2 ^ 1 := by decide
                                      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr1
            omega) k
      have hsub : 2 ^ (r + 1) - 1 = 2 ^ r + (2 ^ r - 1) := by
        have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
        omega
      have h2r_even : (2 : ℤ) ^ r % 2 = 0 := by
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        rw [pow_succ]; omega
      have h2r_mod4 : (2 : ℤ) ^ (r + 1) = 2 * (2 : ℤ) ^ r := by ring
      have h4div : (2 : ℤ) ^ (r + 1) % 4 = 0 := by
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have : (2 : ℤ) ^ (r' + 1 + 1) = 4 * (2 : ℤ) ^ r' := by ring
        rw [this]; omega
      rw [hsub, hsplit]
      by_cases hneg : k < 0
      · simp only [hneg, ↓reduceIte, ih hr1]
        by_cases hcond : -(2 : ℤ) ^ (r + 1) < k ∧ k < (2 : ℤ) ^ (r + 1) ∧ k % 2 ≠ 0
        · have hcond' : -(2 : ℤ) ^ r < k + (2 : ℤ) ^ r ∧ k + (2 : ℤ) ^ r < (2 : ℤ) ^ r ∧ (k + (2 : ℤ) ^ r) % 2 ≠ 0 := by
            rw [h2r_mod4] at hcond; omega
          rw [if_pos hcond', if_pos hcond]
          have hmod : (k + (2 : ℤ) ^ r + (2 : ℤ) ^ r - 1) % 4 = (k + (2 : ℤ) ^ (r + 1) - 1) % 4 := by
            rw [h2r_mod4]; congr 1; ring
          rw [hmod]
        · have hcond' : ¬ (-(2 : ℤ) ^ r < k + (2 : ℤ) ^ r ∧ k + (2 : ℤ) ^ r < (2 : ℤ) ^ r ∧ (k + (2 : ℤ) ^ r) % 2 ≠ 0) := by
            rw [h2r_mod4] at hcond; omega
          rw [if_neg hcond', if_neg hcond]
      · by_cases hpos : 0 < k
        · simp only [hneg, hpos, ↓reduceIte, ih hr1]
          by_cases hcond : -(2 : ℤ) ^ (r + 1) < k ∧ k < (2 : ℤ) ^ (r + 1) ∧ k % 2 ≠ 0
          · have hcond' : -(2 : ℤ) ^ r < k - (2 : ℤ) ^ r ∧ k - (2 : ℤ) ^ r < (2 : ℤ) ^ r ∧ (k - (2 : ℤ) ^ r) % 2 ≠ 0 := by
              rw [h2r_mod4] at hcond; omega
            rw [if_pos hcond', if_pos hcond]
            have hmod : (k - (2 : ℤ) ^ r + (2 : ℤ) ^ r - 1) % 4 = (k + (2 : ℤ) ^ (r + 1) - 1) % 4 := by
              have : k - (2 : ℤ) ^ r + (2 : ℤ) ^ r - 1 = k - 1 := by ring
              rw [this]; omega
            rw [hmod]
          · have hcond' : ¬ (-(2 : ℤ) ^ r < k - (2 : ℤ) ^ r ∧ k - (2 : ℤ) ^ r < (2 : ℤ) ^ r ∧ (k - (2 : ℤ) ^ r) % 2 ≠ 0) := by
              rw [h2r_mod4] at hcond; omega
            rw [if_neg hcond', if_neg hcond]
        · have hk0 : k = 0 := by omega
          subst hk0; simp

/-! ### Part 5: `strip_block_step` & `base_strip_sig` -/

lemma strip_block_step {c : ℕ} (hc : c = 2 ∨ c = 3) {m : ℕ} {sig : ℤ → ℕ} {B H : ℤ × ℕ → Bool}
    (hm : SigMatches c m sig B H) :
    SigMatches c (m + 1) (nextSig sig) (stripEvolve c false B H 16).1 (stripEvolve c false B H 16).2 := by
  obtain ⟨hsig_le, hsig_par, hB, hH⟩ := hm
  -- Erase marks outside radius 14 of active seeds
  set H' : ℤ × ℕ → Bool := fun p =>
    let k := (p.1 + 16) / 32 * 2 + (if (m : ℤ) % 2 = 0 then 0 else 1)
    -- Simpler: use patchH around the nearest 16*k with k ≡ m (mod 2)
    let q := (p.1 + 16 - 16 * ((m : ℤ) % 2)) / 32
    let k0 := 2 * q + (m : ℤ) % 2
    if decide (sig k0 ≠ 0) && decide (-14 ≤ p.1 - 16 * k0) && decide (p.1 - 16 * k0 ≤ 14) then
      patchH c (decide (sig k0 = 2)) (p.1 - 16 * k0) p.2
    else false
  have hH_near : ∀ h d, d ≤ 14 → (∃ u, (∃ k : ℤ, u = 16 * k ∧ sig k ≠ 0) ∧ |h - u| ≤ 14) →
      H (h, d) = H' (h, d) := by
    intro h d hd ⟨u, ⟨k, hu, hk⟩, hdist⟩
    subst hu
    have hdist' := abs_le.mp hdist
    have hpar := hsig_par k hk
    have hk0 : 2 * ((h + 16 - 16 * ((m : ℤ) % 2)) / 32) + (m : ℤ) % 2 = k := by omega
    unfold H'; dsimp only
    rw [hk0]
    have ha : -14 ≤ h - 16 * k := by omega
    have hb : h - 16 * k ≤ 14 := by omega
    simp only [hk, ha, hb, ne_eq, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
    have heq : 16 * k + (h - 16 * k) = h := by ring
    have := hH k hk (h - 16 * k) d ha hb hd
    rwa [heq] at this
  have herase := strip_erase_marks_16 hc false B H H' (fun u => ∃ k : ℤ, u = 16 * k ∧ sig k ≠ 0)
    (fun h d hb => (hB h d).mp hb) hH_near
  -- Helper: on any interval `[16*(k-1), 16*(k+1)]` with `(k - (m+1)) % 2 = 0`,
  -- `(stripEvolve c false B H' 16)` agrees with `strip_two_seed_16` shifted by `16*(k-1)`!
  have hinterval : ∀ k : ℤ, (k - ((m + 1 : ℕ) : ℤ)) % 2 = 0 →
      (∀ h : ℤ, 16 * (k - 1) ≤ h → h ≤ 16 * (k + 1) → ∀ d ≤ 14,
        (stripEvolve c false B H 16).1 (h, d) =
          (decide (nextSig sig k ≠ 0) && decide (d = 0) && decide (h = 16 * k))) ∧
      (nextSig sig k ≠ 0 → ∀ u : ℤ, -14 ≤ u → u ≤ 14 → ∀ d ≤ 14,
        (stripEvolve c false B H 16).2 (16 * k + u, d) = patchH c (decide (nextSig sig k = 2)) u d) := by
    intro k hkpar
    set δ : ℤ := 16 * (k - 1)
    set lc := sig (k - 1)
    set rc := sig (k + 1)
    set Bsh : ℤ × ℕ → Bool := fun p => B (p.1 + δ, p.2)
    set Hsh : ℤ × ℕ → Bool := fun p => H' (p.1 + δ, p.2)
    set B2 : ℤ × ℕ → Bool := fun p =>
      decide (p.2 = 0) && ((decide (lc ≠ 0) && decide (p.1 = 0)) || (decide (rc ≠ 0) && decide (p.1 = 32)))
    set H2 : ℤ × ℕ → Bool := fun p =>
      (decide (lc ≠ 0) && patchH c (decide (lc = 2)) p.1 p.2) ||
      (decide (rc ≠ 0) && patchH c (decide (rc = 2)) (p.1 - 32) p.2)
    have hloc := strip_block_two_seed_local hc Bsh Hsh B2 H2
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
          · have : h = 32 := by unfold δ at hk'; omega
            simp [this, hsk', rc]
        | false =>
          symm; rw [Bool.eq_false_iff]; intro ht
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
          rcases ht with ⟨rfl, ⟨hlc', rfl⟩ | ⟨hrc', rfl⟩⟩
          · have : B (0 + δ, 0) = true := (hB _ _).mpr ⟨rfl, k - 1, by unfold δ; ring, hlc'⟩
            rw [this] at hv; exact Bool.noConfusion hv
          · have : B (32 + δ, 0) = true := (hB _ _).mpr ⟨rfl, k + 1, by unfold δ; ring, hrc'⟩
            rw [this] at hv; exact Bool.noConfusion hv)
      (fun h d hd h1 h2 => by
        unfold Hsh H' H2; dsimp only
        set k0 := 2 * ((h + δ + 16 - 16 * ((m : ℤ) % 2)) / 32) + (m : ℤ) % 2
        have hk0_case : k0 = k - 1 ∨ k0 = k + 1 ∨ (h + δ - 16 * k0 < -14 ∨ 14 < h + δ - 16 * k0) := by
          unfold k0 δ; push_cast at hkpar; omega
        by_cases hwin1 : -14 ≤ h ∧ h ≤ 14
        · have hk0_eq : k0 = k - 1 := by unfold k0 δ; push_cast at hkpar; omega
          rw [hk0_eq]
          have hsub : h + δ - 16 * (k - 1) = h := by unfold δ; ring
          have hfar : patchH c (decide (rc = 2)) (h - 32) d = false := by
            unfold patchH; rw [if_neg (by omega)]
          rw [hsub, hfar, Bool.and_false, Bool.or_false]
          by_cases hlc0 : lc = 0
          · simp [lc, hlc0]
          · simp [lc, hlc0, hwin1.1, hwin1.2]
        · by_cases hwin2 : 18 ≤ h ∧ h ≤ 46
          · have hk0_eq : k0 = k + 1 := by unfold k0 δ; push_cast at hkpar; omega
            rw [hk0_eq]
            have hsub : h + δ - 16 * (k + 1) = h - 32 := by unfold δ; ring
            have hfar : patchH c (decide (lc = 2)) h d = false := by
              unfold patchH; rw [if_neg (by omega)]
            rw [hsub, hfar, Bool.and_false, Bool.false_or]
            by_cases hrc0 : rc = 0
            · simp [rc, hrc0]
            · simp [rc, hrc0, show -14 ≤ h - 32 by omega, show h - 32 ≤ 14 by omega]
          · have hfar1 : patchH c (decide (lc = 2)) h d = false := by
              unfold patchH; rw [if_neg (by omega)]
            have hfar2 : patchH c (decide (rc = 2)) (h - 32) d = false := by
              unfold patchH; rw [if_neg (by omega)]
            rw [hfar1, hfar2, Bool.and_false, Bool.and_false, Bool.or_false]
            have hnotw : ¬ (-14 ≤ h + δ - 16 * k0 ∧ h + δ - 16 * k0 ≤ 14) := by
              rcases hk0_case with heq | heq | hout
              · rw [heq]; unfold δ; omega
              · rw [heq]; unfold δ; omega
              · omega
            split_ifs with hc'
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'; exact (hnotw ⟨hc'.1.2, hc'.2⟩).elim
            · rfl)
      16 le_rfl
    have h2s := strip_two_seed_16 hc lc rc (hsig_le (k - 1)) (hsig_le (k + 1))
    have htr := strip_translate c B H' δ 16
    have hmid_eq : xor (decide (lc ≠ 0)) (decide (rc ≠ 0)) = decide (nextSig sig k ≠ 0) := by
      unfold nextSig lc rc
      by_cases h1 : sig (k - 1) = 0 <;> by_cases h2 : sig (k + 1) = 0 <;> simp [h1, h2]
    constructor
    · intro h hh1 hh2 d hd
      rw [herase.1 (h, d)]
      have heq : (h - δ) + δ = h := by ring
      have ht := (htr (h - δ) d).1
      rw [heq] at ht
      rw [← ht, (hloc (h - δ) d hd (by unfold δ; omega) (by unfold δ; omega)).1]
      rw [h2s.1 (h - δ) (by unfold δ; omega) (by unfold δ; omega) d hd, hmid_eq]
      congr 1; unfold δ; simp [show (h - 16 * (k - 1) = 16) ↔ (h = 16 * k) by omega]
    · intro hns u hu1 hu2 d hd
      rw [herase.2 (16 * k + u) d hd]
      have heq : (16 + u) + δ = 16 * k + u := by unfold δ; ring
      have ht := (htr (16 + u) d).2
      rw [heq] at ht
      rw [← ht, (hloc (16 + u) d hd (by omega) (by omega)).2 (Or.inl (by rcases hc with rfl | rfl <;> omega))]
      have hmid_true : xor (decide (lc ≠ 0)) (decide (rc ≠ 0)) = true := by
        rw [hmid_eq]; exact decide_eq_true hns
      rw [h2s.2 hmid_true u hu1 hu2 d hd]
      have hpos_eq : decide (lc ≠ 0) = decide (nextSig sig k = 2) := by
        unfold nextSig at hns ⊢; unfold lc
        by_cases h1 : sig (k - 1) = 0 <;> by_cases h2 : sig (k + 1) = 0 <;> simp_all
      rw [hpos_eq]
  -- Assemble SigMatches for m + 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k; unfold nextSig; split_ifs <;> omega
  · intro k hk; unfold nextSig at hk
    by_cases h1 : sig (k - 1) ≠ 0 ∧ sig (k + 1) = 0
    · have := hsig_par (k - 1) h1.1; push_cast; omega
    · by_cases h2 : sig (k - 1) = 0 ∧ sig (k + 1) ≠ 0
      · have := hsig_par (k + 1) h2.2; push_cast; omega
      · simp [h1, h2] at hk
  · intro h d
    by_cases hd14 : d ≤ 14
    · set q : ℤ := (h + 16 - 16 * (((m + 1 : ℕ) : ℤ) % 2)) / 32
      set k : ℤ := 2 * q + (((m + 1 : ℕ) : ℤ) % 2)
      have hkpar : (k - ((m + 1 : ℕ) : ℤ)) % 2 = 0 := by unfold k; omega
      have hhi1 : 16 * (k - 1) ≤ h := by unfold k q; omega
      have hhi2 : h ≤ 16 * (k + 1) := by unfold k q; omega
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
      · rintro ⟨rfl, _⟩; exact (hd14 (Nat.zero_le 14)).elim
  · intro k hk u d hu1 hu2 hd
    have hkpar : (k - ((m + 1 : ℕ) : ℤ)) % 2 = 0 := by
      unfold nextSig at hk
      by_cases h1 : sig (k - 1) ≠ 0 ∧ sig (k + 1) = 0
      · have := hsig_par (k - 1) h1.1; push_cast; omega
      · by_cases h2 : sig (k - 1) = 0 ∧ sig (k + 1) ≠ 0
        · have := hsig_par (k + 1) h2.2; push_cast; omega
        · simp [h1, h2] at hk
    exact (hinterval k hkpar).2 hk u hu1 hu2 d hd

lemma base_strip_sig {c : ℕ} (hc : c = 2 ∨ c = 3) :
    ∀ m ≥ 1, SigMatches c m (pascalSig m)
      (stripEvolve c false stripOrigin stripOrigin (16 * m)).1
      (stripEvolve c false stripOrigin stripOrigin (16 * m)).2 := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      change SigMatches c 1 (pascalSig 1) (stripEvolve c false stripOrigin stripOrigin 16).1
        (stripEvolve c false stripOrigin stripOrigin 16).2
      have hm16 := originStripBits_matches hc 16 le_rfl
      have hbar : checkBarrier c = true := by rcases hc with rfl | rfl; exact barrier2_verified; exact barrier3_verified
      unfold checkBarrier at hbar; simp only [Bool.and_eq_true, beq_iff_eq] at hbar
      have horig := hbar.1.1.1
      unfold originStripBits at horig
      clear hbar
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k; unfold pascalSig; split_ifs <;> omega
      · intro k hk; unfold pascalSig at hk; split_ifs at hk <;> omega
      · intro h d
        by_cases hwin : -80 ≤ h ∧ h ≤ 120 ∧ d ≤ 14
        · set ix : ℕ := (h + 80).toNat
          have hix_le : ix ≤ 200 := by unfold ix; omega
          have hmB := (hm16.2 ix d hix_le hwin.2.2).1
          have hh_eq : (ix : ℤ) - ((80 : ℕ) : ℤ) = h := by unfold ix; omega
          rw [hh_eq] at hmB
          rw [← hmB, horig, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
              testBit_one_eq_decide, testBit_one_eq_decide]
          have hb64 : (decide (64 ≤ d * 208 + ix) && decide (d * 208 + ix - 64 = 0)) =
              decide (d = 0 ∧ h = -16) := by
            by_cases h1 : d = 0 ∧ h = -16
            · rcases h1 with ⟨rfl, rfl⟩; have : ix = 64 := by unfold ix; omega
              rw [this]; decide
            · have hne : d * 208 + ix ≠ 64 := by unfold ix; omega
              by_cases hle : 64 ≤ d * 208 + ix
              · have : d * 208 + ix - 64 ≠ 0 := by omega
                simp [hle, this, h1]
              · simp [hle, h1]
          have hb96 : (decide (96 ≤ d * 208 + ix) && decide (d * 208 + ix - 96 = 0)) =
              decide (d = 0 ∧ h = 16) := by
            by_cases h1 : d = 0 ∧ h = 16
            · rcases h1 with ⟨rfl, rfl⟩; have : ix = 96 := by unfold ix; omega
              rw [this]; decide
            · have hne : d * 208 + ix ≠ 96 := by unfold ix; omega
              by_cases hle : 96 ≤ d * 208 + ix
              · have : d * 208 + ix - 96 ≠ 0 := by omega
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
            by_cases hd14 : d ≤ 14
            · obtain ⟨u, hu, _, h2'⟩ := strip_B_reach hc false stripOrigin stripOrigin
                (fun x => x = 0) (fun h' d' hb' => by
                  unfold stripOrigin at hb'; rw [decide_eq_true_eq] at hb'
                  rcases Prod.mk.inj hb' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) 16 h d hb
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
          set ix : ℕ := (u + 64).toNat
          have hix_le : ix ≤ 200 := by unfold ix; omega
          have hmH := (hm16.2 ix d hix_le hd).2
          have hh_eq : (ix : ℤ) - ((80 : ℕ) : ℤ) = 16 * (-1) + u := by unfold ix; omega
          rw [hh_eq] at hmH; rw [← hmH]
          unfold patchH; simp only [hu1, hu2, hd, and_self, ↓reduceIte]
          have hneg : decide (pascalSig 1 (-1) = 2) = false := by decide
          rw [hneg]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
        · by_cases h2 : k = 1
          · subst h2
            set ix : ℕ := (u + 96).toNat
            have hix_le : ix ≤ 200 := by unfold ix; omega
            have hmH := (hm16.2 ix d hix_le hd).2
            have hh_eq : (ix : ℤ) - ((80 : ℕ) : ℤ) = 16 * 1 + u := by unfold ix; omega
            rw [hh_eq] at hmH; rw [← hmH]
            unfold patchH; simp only [hu1, hu2, hd, and_self, ↓reduceIte]
            have hpos : decide (pascalSig 1 1 = 2) = true := by decide
            rw [hpos]; simp only [↓reduceIte]; rfl
          · simp [h1, h2] at hk
    · have heq : 16 * (m + 1) = 16 * m + 16 := by ring
      have hps : pascalSig (m + 1) = nextSig (pascalSig m) := funext (pascalSig_succ m)
      rw [heq, stripEvolve_add, hps]
      exact strip_block_step hc (ih (by omega))

/-! ### Part 6: Exterior Cut (Facts 1 & 2) and `actual_eq_copy_exterior` -/

def depth (T : ℕ) (p : Cell) : ℤ :=
  min (2 * (T : ℤ) - |p.1|) (min (2 * (T : ℤ) - |p.2|) (3 * (T : ℤ) - |p.1| - |p.2|))

def tipB (T : ℕ) (p : Cell) : Bool :=
  knightList.any (fun d => decide (p = ((T : ℤ) * d.1, (T : ℤ) * d.2)))

def virtBH (T : ℕ) (s : ℕ) : (Cell → Bool) × (Cell → Bool) :=
  evolve (tipB T) (baseBH T).2 s

lemma depth_step {T : ℕ} {p d : Cell} (hd : d ∈ knightList) :
    depth T (p + d) ≤ depth T p + 3 ∧ depth T p ≤ depth T (p + d) + 3 := by
  have hb := knight_delta hd
  have hx := abs_le.mp hb.1
  have hy := abs_le.mp hb.2.1
  have hxy := hb.2.2
  have a1 : |p.1 + d.1| ≤ |p.1| + |d.1| := abs_add_le p.1 d.1
  have a2 : |p.1| ≤ |p.1 + d.1| + |d.1| := by
    have : p.1 = (p.1 + d.1) + (-d.1) := by ring
    calc |p.1| = |(p.1 + d.1) + (-d.1)| := congrArg abs this
      _ ≤ |p.1 + d.1| + |-d.1| := abs_add_le _ _
      _ = |p.1 + d.1| + |d.1| := by rw [abs_neg]
  have b1 : |p.2 + d.2| ≤ |p.2| + |d.2| := abs_add_le p.2 d.2
  have b2 : |p.2| ≤ |p.2 + d.2| + |d.2| := by
    have : p.2 = (p.2 + d.2) + (-d.2) := by ring
    calc |p.2| = |(p.2 + d.2) + (-d.2)| := congrArg abs this
      _ ≤ |p.2 + d.2| + |-d.2| := abs_add_le _ _
      _ = |p.2 + d.2| + |d.2| := by rw [abs_neg]
  unfold depth; simp only [Prod.fst_add, Prod.snd_add]
  omega

lemma tipB_symm (T : ℕ) (x y : ℤ) :
    tipB T (y, x) = tipB T (x, y) ∧
    tipB T (-x, y) = tipB T (x, y) ∧
    tipB T (x, -y) = tipB T (x, y) := by
  have hgen : ∀ (f : Cell → Cell), (∀ a b, f (a, b) = f (a, b)) →
      (∀ d : Cell, f ((T : ℤ) * d.1, (T : ℤ) * d.2) = ((T : ℤ) * (f d).1, (T : ℤ) * (f d).2)) →
      Function.Injective f → (knightList.map f).Perm knightList →
      ∀ p, tipB T (f p) = tipB T p := by
    intro f _ hmul hinj hperm p
    unfold tipB
    cases hv : knightList.any (fun d => decide (p = ((T : ℤ) * d.1, (T : ℤ) * d.2))) with
    | true =>
      rw [List.any_eq_true] at hv ⊢
      rcases hv with ⟨d, hd, hp⟩
      rw [decide_eq_true_eq] at hp
      refine ⟨f d, hperm.subset (List.mem_map.mpr ⟨d, hd, rfl⟩), ?_⟩
      rw [decide_eq_true_eq, hp, hmul]
    | false =>
      rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
      rcases hA with ⟨d', hd', hp'⟩
      rw [decide_eq_true_eq] at hp'
      have hm := hperm.symm.subset hd'
      rw [List.mem_map] at hm
      rcases hm with ⟨d, hd, rfl⟩
      rw [← hmul] at hp'
      have hpeq := hinj hp'
      have : knightList.any (fun d => decide (p = ((T : ℤ) * d.1, (T : ℤ) * d.2))) = true :=
        List.any_eq_true.mpr ⟨d, hd, decide_eq_true hpeq⟩
      rw [hv] at this; exact Bool.noConfusion this
  refine ⟨?_, ?_, ?_⟩
  · exact hgen (fun p => (p.2, p.1)) (fun _ _ => rfl) (fun _ => rfl)
      (fun ⟨a, b⟩ ⟨c, d⟩ h => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl) (by decide) (x, y)
  · exact hgen (fun p => (-p.1, p.2)) (fun _ _ => rfl)
      (fun d => by apply Prod.ext <;> dsimp only <;> ring)
      (fun ⟨a, b⟩ ⟨c, d⟩ h => by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (by omega) h2)
      (by decide) (x, y)
  · exact hgen (fun p => (p.1, -p.2)) (fun _ _ => rfl)
      (fun d => by apply Prod.ext <;> dsimp only <;> ring)
      (fun ⟨a, b⟩ ⟨c, d⟩ h => by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h1 (by omega))
      (by decide) (x, y)

/-- Fact 1: At any dyadic `T = 2^k ≥ 256`, on `depth T p ≤ 14`, `(baseBH T).1 p = tipB T p`! -/
lemma exterior_births_eq_tips {k : ℕ} (hk : 8 ≤ k) (p : Cell) (hdep : depth (2 ^ k) p ≤ 14) :
    (baseBH (2 ^ k)).1 p = tipB (2 ^ k) p := by
  set T : ℕ := 2 ^ k
  set r : ℕ := k - 4
  have hr4 : 4 ≤ r := by unfold r; omega
  have hT_eq : T = 16 * 2 ^ r := by
    unfold T r
    calc 2 ^ k = 2 ^ (4 + (k - 4)) := by congr 1; omega
      _ = 2 ^ 4 * 2 ^ (k - 4) := pow_add 2 4 (k - 4)
      _ = 16 * 2 ^ (k - 4) := by rfl
  have hTz : (T : ℤ) = 16 * (2 : ℤ) ^ r := by exact_mod_cast hT_eq
  -- First prove for axial face `0 ≤ x` and `2*T - x ≤ 14`:
  have haxial : ∀ x y : ℤ, 0 ≤ x → 2 * (T : ℤ) - x ≤ 14 → (baseBH T).1 (x, y) = tipB T (x, y) := by
    intro x y hx hdx
    by_cases hle : x ≤ 2 * (T : ℤ)
    · set d : ℕ := (2 * (T : ℤ) - x).toNat
      have hd14 : d ≤ 14 := by unfold d; omega
      have hbr := (strip_base_bridge (Or.inl rfl) T (y, d)).1
      unfold baseStripB at hbr
      simp only [↓reduceIte, hd14, decide_true, Bool.true_and] at hbr
      have hx_eq : 2 * (T : ℤ) - (d : ℤ) = x := by unfold d; omega
      rw [hx_eq] at hbr
      have hsig := base_strip_sig (Or.inl rfl) (2 ^ r) Nat.one_le_two_pow
      rw [← hT_eq] at hsig
      cases hv : (baseBH T).1 (x, y) with
      | true =>
        rw [← hbr] at hv
        obtain ⟨hd0, k', hk', hne⟩ := (hsig.2.2.1 y d).mp hv
        rw [pascalSig_pow2] at hne
        have hr0 : r ≠ 0 := by omega
        simp only [hr0, ↓reduceIte] at hne
        have hxT : x = 2 * (T : ℤ) := by omega
        by_cases h1 : k' = -(2 : ℤ) ^ r
        · have hyT : y = -(T : ℤ) := by rw [hk', h1, hTz]; ring
          symm; unfold tipB; rw [List.any_eq_true]
          exact ⟨(2, -1), by decide, decide_eq_true (Prod.ext (by omega) (by omega))⟩
        · by_cases h2 : k' = (2 : ℤ) ^ r
          · have hyT : y = (T : ℤ) := by rw [hk', h2, hTz]
            symm; unfold tipB; rw [List.any_eq_true]
            exact ⟨(2, 1), by decide, decide_eq_true (Prod.ext (by omega) (by omega))⟩
          · simp [h1, h2] at hne
      | false =>
        symm; rw [Bool.eq_false_iff]; intro htip
        unfold tipB at htip; rw [List.any_eq_true] at htip
        rcases htip with ⟨m, hm, hpm⟩
        rw [decide_eq_true_eq] at hpm
        rcases Prod.mk.inj hpm with ⟨hx', hy'⟩
        have hT256 : 256 ≤ T := by unfold T; exact le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) hk)
        simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hm
        have hm2 : m = (2, 1) ∨ m = (2, -1) := by
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at hx'; try omega)
          · left; rfl
          · right; rfl
        have hd0 : d = 0 := by rcases hm2 with rfl | rfl <;> (unfold d; dsimp only at hx'; omega)
        have htrue : (stripEvolve 2 false stripOrigin stripOrigin T).1 (y, d) = true := by
          rw [hsig.2.2.1]; refine ⟨hd0, ?_⟩
          rcases hm2 with rfl | rfl
          · refine ⟨(2 : ℤ) ^ r, by dsimp only at hy'; rw [hy', hTz]; ring, ?_⟩
            rw [pascalSig_pow2]; have hr0 : r ≠ 0 := by omega
            have hne : (2 : ℤ) ^ r ≠ -(2 : ℤ) ^ r := by
              have : (0 : ℤ) < (2 : ℤ) ^ r := by positivity
              omega
            simp [hr0, hne]
          · refine ⟨-(2 : ℤ) ^ r, by dsimp only at hy'; rw [hy', hTz]; ring, ?_⟩
            rw [pascalSig_pow2]
            have hr0 : r ≠ 0 := by omega
            simp [hr0]
        rw [hbr, hv] at htrue; exact Bool.noConfusion htrue
    · have hB0 : (baseBH T).1 (x, y) = false := by
        cases hv : (baseBH T).1 (x, y) with | false => rfl | true =>
          exfalso; have := abs_le.mp (baseB_inD T _ hv).1; dsimp only at this; omega
      have hT0 : tipB T (x, y) = false := by
        rw [Bool.eq_false_iff]; intro hA; unfold tipB at hA; rw [List.any_eq_true] at hA
        rcases hA with ⟨m, hm, hp⟩; rw [decide_eq_true_eq] at hp
        have hmx := abs_le.mp (knight_delta hm).1
        rcases Prod.mk.inj hp with ⟨hx', _⟩; nlinarith
      exact hB0.trans hT0.symm
  -- Also diagonal face `x ≤ 0, y ≥ 0` and `3*T + x - y ≤ 14`:
  have hdiag : ∀ x y : ℤ, x ≤ 0 → 0 ≤ y → 3 * (T : ℤ) + x - y ≤ 14 → (baseBH T).1 (x, y) = tipB T (x, y) := by
    intro x y hx hy hdd
    by_cases hle : 0 ≤ 3 * (T : ℤ) + x - y
    · set d : ℕ := (3 * (T : ℤ) + x - y).toNat
      have hd14 : d ≤ 14 := by unfold d; omega
      have hbr := (strip_base_bridge (Or.inr rfl) T (x + y, d)).1
      unfold baseStripB at hbr
      have hpar : (x + y + (d : ℤ) - 3 * (T : ℤ)) % 2 = 0 := by unfold d; omega
      simp only [show ¬(3 = 2) by decide, ↓reduceIte, hd14, hpar, decide_true, Bool.true_and] at hbr
      have hcell : ((x + y + (d : ℤ) - 3 * (T : ℤ)) / 2, (x + y - (d : ℤ) + 3 * (T : ℤ)) / 2) = (x, y) := by
        apply Prod.ext <;> (unfold d; omega)
      rw [hcell] at hbr
      have hsig := base_strip_sig (Or.inr rfl) (2 ^ r) Nat.one_le_two_pow
      rw [← hT_eq] at hsig
      cases hv : (baseBH T).1 (x, y) with
      | true =>
        rw [← hbr] at hv
        obtain ⟨hd0, k', hk', hne⟩ := (hsig.2.2.1 (x + y) d).mp hv
        rw [pascalSig_pow2] at hne
        have hr0 : r ≠ 0 := by omega
        simp only [hr0, ↓reduceIte] at hne
        have hxy3 : y - x = 3 * (T : ℤ) := by unfold d at hd0; omega
        by_cases h1 : k' = -(2 : ℤ) ^ r
        · have hsum : x + y = -(T : ℤ) := by rw [hk', h1, hTz]; ring
          have hxT : x = -2 * (T : ℤ) := by omega
          have hyT : y = (T : ℤ) := by omega
          symm; unfold tipB; rw [List.any_eq_true]
          exact ⟨(-2, 1), by decide, decide_eq_true (Prod.ext (by omega) (by omega))⟩
        · by_cases h2 : k' = (2 : ℤ) ^ r
          · have hsum : x + y = (T : ℤ) := by rw [hk', h2, hTz]
            have hxT : x = -(T : ℤ) := by omega
            have hyT : y = 2 * (T : ℤ) := by omega
            symm; unfold tipB; rw [List.any_eq_true]
            exact ⟨(-1, 2), by decide, decide_eq_true (Prod.ext (by omega) (by omega))⟩
          · simp [h1, h2] at hne
      | false =>
        symm; rw [Bool.eq_false_iff]; intro htip
        unfold tipB at htip; rw [List.any_eq_true] at htip
        rcases htip with ⟨m, hm, hpm⟩; rw [decide_eq_true_eq] at hpm
        rcases Prod.mk.inj hpm with ⟨hx', hy'⟩
        have hT256 : 256 ≤ T := by unfold T; exact le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) hk)
        simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hm
        have hm2 : m = (-1, 2) ∨ m = (-2, 1) := by
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at hx' hy'; try omega)
          · left; rfl
          · right; rfl
        have hd0 : d = 0 := by rcases hm2 with rfl | rfl <;> (unfold d; dsimp only at hx' hy'; omega)
        have htrue : (stripEvolve 3 false stripOrigin stripOrigin T).1 (x + y, d) = true := by
          rw [hsig.2.2.1]; refine ⟨hd0, ?_⟩
          rcases hm2 with rfl | rfl
          · refine ⟨(2 : ℤ) ^ r, by dsimp only at hx' hy'; rw [hx', hy', hTz]; ring, ?_⟩
            rw [pascalSig_pow2]; have hr0 : r ≠ 0 := by omega
            have hne : (2 : ℤ) ^ r ≠ -(2 : ℤ) ^ r := by
              have : (0 : ℤ) < (2 : ℤ) ^ r := by positivity
              omega
            simp [hr0, hne]
          · refine ⟨-(2 : ℤ) ^ r, by dsimp only at hx' hy'; rw [hx', hy', hTz]; ring, ?_⟩
            rw [pascalSig_pow2]
            have hr0 : r ≠ 0 := by omega
            simp [hr0]
        rw [hbr, hv] at htrue; exact Bool.noConfusion htrue
    · have hB0 : (baseBH T).1 (x, y) = false := by
        cases hv : (baseBH T).1 (x, y) with | false => rfl | true =>
          exfalso; have := (baseB_inD T _ hv).2.2; dsimp only at this
          have := neg_le_abs x; have := le_abs_self y; omega
      have hT0 : tipB T (x, y) = false := by
        rw [Bool.eq_false_iff]; intro hA; unfold tipB at hA; rw [List.any_eq_true] at hA
        rcases hA with ⟨m, hm, hp⟩; rw [decide_eq_true_eq] at hp
        have hm3 := (knight_delta hm).2.2
        have h1 := neg_le_abs m.1; have h2 := le_abs_self m.2
        rcases Prod.mk.inj hp with ⟨hx', hy'⟩; nlinarith
      exact hB0.trans hT0.symm
  -- Dispatch on which component of `depth` is ≤ 14
  rcases p with ⟨x, y⟩
  unfold depth at hdep
  rcases min_le_iff.mp hdep with hx | hyz
  · by_cases hxp : 0 ≤ x
    · exact haxial x y hxp (by rw [abs_of_nonneg hxp] at hx; exact hx)
    · rw [← (baseBH_nx T x y).1, ← (tipB_symm T x y).2.1]
      exact haxial (-x) y (by omega) (by rw [abs_of_neg (by omega)] at hx; exact hx)
  · rcases min_le_iff.mp hyz with hy | hxy
    · rw [← (baseBH_sw T x y).1, ← (tipB_symm T x y).1]
      by_cases hyp : 0 ≤ y
      · exact haxial y x hyp (by rw [abs_of_nonneg hyp] at hy; exact hy)
      · rw [← (baseBH_nx T y x).1, ← (tipB_symm T y x).2.1]
        exact haxial (-y) x (by omega) (by rw [abs_of_neg (by omega)] at hy; exact hy)
    · by_cases hxp : x ≤ 0 <;> by_cases hyp : 0 ≤ y
      · exact hdiag x y hxp hyp (by rw [abs_of_nonpos hxp, abs_of_nonneg hyp] at hxy; linarith)
      · rw [← (baseBH_ny T x y).1, ← (tipB_symm T x y).2.2]
        exact hdiag x (-y) hxp (by omega) (by rw [abs_of_nonpos hxp, abs_of_neg (by omega)] at hxy; linarith)
      · rw [← (baseBH_nx T x y).1, ← (tipB_symm T x y).2.1]
        exact hdiag (-x) y (by omega) hyp (by rw [abs_of_pos (by omega), abs_of_nonneg hyp] at hxy; linarith)
      · rw [← (baseBH_nx T x y).1, ← (baseBH_ny T (-x) y).1, ← (tipB_symm T x y).2.1, ← (tipB_symm T (-x) y).2.2]
        exact hdiag (-x) (-y) (by omega) (by omega) (by rw [abs_of_pos (by omega), abs_of_neg (by omega)] at hxy; linarith)

/-- Strip-level cut at `T = 2^k ≥ 256` from `shCutOk` (at `T = 256`) + mod-64/endpoint shift! -/
lemma strip_cut_edge {c : ℕ} (hc : c = 2 ∨ c = 3) {k : ℕ} (hk : 8 ≤ k)
    {d : ℕ} (hd1 : 6 ≤ d) (hd2 : d ≤ 8)
    {h : ℤ} (hbound : |h| ≤ if c = 2 then ((2 ^ k : ℕ) : ℤ) else ((2 ^ k : ℕ) : ℤ) - (d : ℤ))
    (hpar : c = 3 → (h + (d : ℤ)) % 2 = 0)
    {dh : ℤ} {dd : ℕ} (h8 : 8 < d + dd)
    (hstep : (c = 2 ∧ ((dh = 1 ∧ dd = 2) ∨ (dh = -1 ∧ dd = 2) ∨ (dh = 2 ∧ dd = 1) ∨ (dh = -2 ∧ dd = 1))) ∨
             (c = 3 ∧ ((dh = 3 ∧ dd = 1) ∨ (dh = 1 ∧ dd = 3) ∨ (dh = -1 ∧ dd = 3) ∨ (dh = -3 ∧ dd = 1)))) :
    (stripEvolve c false stripOrigin stripOrigin (2 ^ k)).2 (h, d) = true ∨
    (stripEvolve c false stripOrigin stripOrigin (2 ^ k)).2 (h + dh, d + dd) = true := by
  set T : ℕ := 2 ^ k
  set r : ℕ := k - 4
  have hr4 : 4 ≤ r := by unfold r; omega
  have hT_eq : T = 16 * 2 ^ r := by
    unfold T r
    calc 2 ^ k = 2 ^ (4 + (k - 4)) := by congr 1; omega
      _ = 2 ^ 4 * 2 ^ (k - 4) := pow_add 2 4 (k - 4)
      _ = 16 * 2 ^ (k - 4) := by rfl
  have hTz : (T : ℤ) = 16 * (2 : ℤ) ^ r := by exact_mod_cast hT_eq
  have hT256 : 256 ≤ T := by unfold T; exact le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) hk)
  have h64div : ((T : ℤ) - 256) % 64 = 0 := by
    have h64 : 64 ∣ T := by
      unfold T; exact dvd_trans (by decide : 64 ∣ 2 ^ 6) (Nat.pow_dvd_pow 2 (by omega))
    rcases h64 with ⟨q, hq⟩; push_cast [hq]; omega
  have hT16 : T = 16 * (2 ^ r - 1) + 16 := by
    have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
  -- Choose shift `δ` divisible by 64 so `h0 = h - δ` lands in `[-bound256, bound256]`
  -- and the 33-unit window `[h0 - 33, h0 + 33]` has identical seeds to `T = 256`!
  set δ : ℤ :=
    if h ≤ -(T : ℤ) + 200 then -((T : ℤ) - 256)
    else if (T : ℤ) - 200 ≤ h then (T : ℤ) - 256
    else 64 * ((h + 32) / 64)
  set h0 : ℤ := h - δ
  have hδ64 : δ % 64 = 0 := by unfold δ; split_ifs <;> omega
  have hh0_bnd : |h0| ≤ if c = 2 then 256 else 256 - (d : ℤ) := by
    have hba := abs_le.mp hbound
    unfold h0 δ
    split_ifs at hba ⊢ <;> (rw [abs_le]; omega)
  have hh0_par : c = 3 → (h0 + (d : ℤ)) % 2 = 0 := by intro h3; have := hpar h3; unfold h0; omega
  -- Define clean patch-only initial state for any dyadic `T' = 16 * 2^r'` at `t = T' - 16`:
  let mkB (R : ℕ) : ℤ × ℕ → Bool := fun p =>
    decide (p.2 = 0) && decide (p.1 % 16 = 0) && decide (pascalSig (2 ^ R - 1) (p.1 / 16) ≠ 0)
  let mkH (R : ℕ) : ℤ × ℕ → Bool := fun p =>
    let q := (p.1 + 16 - 16) / 32
    let k0 := 2 * q + 1
    if decide (pascalSig (2 ^ R - 1) k0 ≠ 0) && decide (-14 ≤ p.1 - 16 * k0) && decide (p.1 - 16 * k0 ≤ 14) then
      patchH c (decide (pascalSig (2 ^ R - 1) k0 = 2)) (p.1 - 16 * k0) p.2
    else false
  -- Both `T` and `256` evolve from `(mkB r, mkH r)` and `(mkB 4, mkH 4)` via `strip_erase_marks_16`!
  have hsig_T := base_strip_sig hc (2 ^ r - 1) (by have : 2 ≤ 2 ^ r := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)); omega)
  have hmk_eq : ∀ (R : ℕ) (hR : 4 ≤ R),
      let stPrev := stripEvolve c false stripOrigin stripOrigin (16 * (2 ^ R - 1))
      (∀ p, (stripEvolve c false stPrev.1 stPrev.2 16).1 p = (stripEvolve c false (mkB R) (mkH R) 16).1 p) ∧
      (∀ h' d', d' ≤ 14 → (stripEvolve c false stPrev.1 stPrev.2 16).2 (h', d') =
        (stripEvolve c false (mkB R) (mkH R) 16).2 (h', d')) := by
    intro R hR stPrev
    have hsigR := base_strip_sig hc (2 ^ R - 1) (by have : 16 ≤ 2 ^ R := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hR); omega)
    have hBeq : stPrev.1 = mkB R := by
      funext ⟨h', d'⟩; unfold mkB
      cases hv : stPrev.1 (h', d') with
      | true =>
        obtain ⟨rfl, k', rfl, hne⟩ := hsigR.2.2.1 h' d' |>.mp hv
        have : (16 * k') % 16 = 0 := by omega
        have : (16 * k') / 16 = k' := by omega
        simp_all
      | false =>
        symm; rw [Bool.eq_false_iff]; intro ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        have : stPrev.1 (h', d') = true := (hsigR.2.2.1 h' d').mpr ⟨ht.1.1, h' / 16, by omega, ht.2⟩
        rw [this] at hv; exact Bool.noConfusion hv
    rw [hBeq]
    apply strip_erase_marks_16 hc false (mkB R) stPrev.2 (mkH R)
      (fun u => ∃ k' : ℤ, u = 16 * k' ∧ pascalSig (2 ^ R - 1) k' ≠ 0)
      (fun h' d' hb' => by rw [← hBeq] at hb'; exact (hsigR.2.2.1 h' d').mp hb')
    intro h' d' hd' ⟨u, ⟨k', hu, hne⟩, hdist⟩
    subst hu
    have hdist' := abs_le.mp hdist
    have hodd : k' % 2 ≠ 0 := by
      rw [pascalSig_pow2_sub_one R (by omega)] at hne
      by_cases hc' : -(2 : ℤ) ^ R < k' ∧ k' < (2 : ℤ) ^ R ∧ k' % 2 ≠ 0
      · exact hc'.2.2
      · rw [if_neg hc'] at hne; exact (hne rfl).elim
    have hk0 : 2 * ((h' + 16 - 16) / 32) + 1 = k' := by omega
    unfold mkH; dsimp only; rw [hk0]
    have ha : -14 ≤ h' - 16 * k' := by omega
    have hb : h' - 16 * k' ≤ 14 := by omega
    simp only [hne, ha, hb, ne_eq, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
    have heq : 16 * k' + (h' - 16 * k') = h' := by ring
    have := hsigR.2.2.2 k' hne (h' - 16 * k') d' ha hb hd'
    rwa [heq] at this
  -- Compare `stripEvolve c false (mkB r) (mkH r) 16` at `(h, d)` and `(h + dh, d + dd)`
  -- with `stripEvolve c false (mkB 4) (mkH 4) 16` at `(h0, d)` and `(h0 + dh, d + dd)` using `strip_local`!
  have hsig_agree : ∀ k' : ℤ, h0 - 50 ≤ 16 * k' → 16 * k' ≤ h0 + 50 →
      pascalSig (2 ^ r - 1) (k' + δ / 16) = pascalSig (2 ^ 4 - 1) k' := by
    intro k' hk1 hk2
    rw [pascalSig_pow2_sub_one r (by omega), pascalSig_pow2_sub_one 4 (by decide)]
    have h2r : (2 : ℤ) ^ r * 16 = (T : ℤ) := by rw [hTz]; ring
    have hba := abs_le.mp hbound
    have hmod4 : (k' + δ / 16 + (2 : ℤ) ^ r - 1) % 4 = (k' + (2 : ℤ) ^ 4 - 1) % 4 := by
      have hr_mod4 : (2 : ℤ) ^ r % 4 = 0 := by
        have : 4 ∣ 2 ^ r := dvd_trans (by decide : 4 ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 (by omega))
        rcases this with ⟨q, hq⟩; push_cast [hq]; omega
      omega
    have hodd_iff : ((k' + δ / 16) % 2 ≠ 0) ↔ (k' % 2 ≠ 0) := by omega
    have hrange_iff : (-(2 : ℤ) ^ r < k' + δ / 16 ∧ k' + δ / 16 < (2 : ℤ) ^ r) ↔
        (-(2 : ℤ) ^ 4 < k' ∧ k' < (2 : ℤ) ^ 4) := by
      unfold h0 at hk1 hk2
      unfold δ at hk1 hk2 ⊢
      split_ifs at hk1 hk2 ⊢ <;> omega
    by_cases hc4 : -(2 : ℤ) ^ 4 < k' ∧ k' < (2 : ℤ) ^ 4 ∧ k' % 2 ≠ 0
    · have hcr : -(2 : ℤ) ^ r < k' + δ / 16 ∧ k' + δ / 16 < (2 : ℤ) ^ r ∧ (k' + δ / 16) % 2 ≠ 0 :=
        ⟨(hrange_iff.mpr ⟨hc4.1, hc4.2.1⟩).1, (hrange_iff.mpr ⟨hc4.1, hc4.2.1⟩).2, hodd_iff.mpr hc4.2.2⟩
      rw [if_pos hcr, if_pos hc4, hmod4]
    · have hcr : ¬ (-(2 : ℤ) ^ r < k' + δ / 16 ∧ k' + δ / 16 < (2 : ℤ) ^ r ∧ (k' + δ / 16) % 2 ≠ 0) := by
        rintro ⟨a, b, c'⟩; exact hc4 ⟨(hrange_iff.mp ⟨a, b⟩).1, (hrange_iff.mp ⟨a, b⟩).2, hodd_iff.mp c'⟩
      rw [if_neg hcr, if_neg hc4]
  have hloc := strip_local hc false false
    (fun p => mkB r (p.1 + δ, p.2)) (fun p => mkH r (p.1 + δ, p.2))
    (mkB 4) (mkH 4) 16 (h0 - 3) (h0 + 3) (Or.inl rfl)
    (fun h' d' hd' h1 h2 => by
      constructor
      · unfold mkB; dsimp only
        by_cases h16 : h' % 16 = 0
        · have h16' : (h' + δ) % 16 = 0 := by omega
          have hdiv : (h' + δ) / 16 = h' / 16 + δ / 16 := by omega
          rw [hdiv, hsig_agree (h' / 16) (by omega) (by omega)]
          simp [h16, h16']
        · have h16' : (h' + δ) % 16 ≠ 0 := by omega
          simp [h16, h16']
      · unfold mkH; dsimp only
        set k0 := 2 * ((h' + 16 - 16) / 32) + 1
        have hk0' : 2 * ((h' + δ + 16 - 16) / 32) + 1 = k0 + δ / 16 := by unfold k0; omega
        rw [hk0']
        have hsub : h' + δ - 16 * (k0 + δ / 16) = h' - 16 * k0 := by omega
        rw [hsub]
        have hdist : -16 ≤ h' - 16 * k0 ∧ h' - 16 * k0 ≤ 16 := by unfold k0; omega
        rw [hsig_agree k0 (by omega) (by omega)])
    16 le_rfl
  have hdh_bnd : -3 ≤ dh ∧ dh ≤ 3 ∧ d + dd ≤ 14 := by
    rcases hstep with ⟨_, h1 | h2 | h3 | h4⟩ | ⟨_, h1 | h2 | h3 | h4⟩ <;> omega
  have htr_r := strip_translate c (mkB r) (mkH r) δ 16
  have hEq1 : (stripEvolve c false stripOrigin stripOrigin T).2 (h, d) =
      (stripEvolve c false (mkB 4) (mkH 4) 16).2 (h0, d) := by
    rw [hT16, stripEvolve_add, (hmk_eq r hr4).2 h d (by omega)]
    have heq : h0 + δ = h := by unfold h0; ring
    have ht := (htr_r h0 d).2; rw [heq] at ht
    rw [← ht]
    exact (hloc h0 d (by omega) (by omega) (by omega)).2
  have hEq2 : (stripEvolve c false stripOrigin stripOrigin T).2 (h + dh, d + dd) =
      (stripEvolve c false (mkB 4) (mkH 4) 16).2 (h0 + dh, d + dd) := by
    rw [hT16, stripEvolve_add, (hmk_eq r hr4).2 (h + dh) (d + dd) hdh_bnd.2.2]
    have heq : (h0 + dh) + δ = h + dh := by unfold h0; ring
    have ht := (htr_r (h0 + dh) (d + dd)).2; rw [heq] at ht
    rw [← ht]
    exact (hloc (h0 + dh) (d + dd) hdh_bnd.2.2 (by omega) (by omega)).2
  rw [hEq1, hEq2]
  -- Now evaluate `(stripEvolve c false (mkB 4) (mkH 4) 16)` via `sh16` in `checkBarrier c`!
  set shellSeeds : List (ℕ × Bool) := (List.range 16).map fun j => (80 + 32 * j, j % 2 == 1)
  set sh0 := buildSeedBitsNat (originStripBits c).2 false 320 640 shellSeeds
  have hm_sh0 : StripBitMatches false 320 640 (mkB 4) (mkH 4) sh0 := by
    apply buildSeedBitsNat_matches c false (by decide) (by decide) (by decide) shellSeeds
    · intro pr hpr; unfold shellSeeds at hpr; rw [List.mem_map] at hpr
      rcases hpr with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj; omega
    · intro p1 hp1 p2 hp2 hne; unfold shellSeeds at hp1 hp2
      rw [List.mem_map] at hp1 hp2
      rcases hp1 with ⟨j1, hj1, rfl⟩; rcases hp2 with ⟨j2, hj2, rfl⟩
      have hne' : j1 ≠ j2 := by intro h; subst h; exact hne rfl
      omega
    · intro ix d' _ _ _
      unfold mkB shellSeeds
      rw [pascalSig_pow2_sub_one 4 (by decide)]
      by_cases hd0 : d' = 0
      · subst hd0; simp only [decide_true, Bool.true_and]
        by_cases hex : ∃ j < 16, 80 + 32 * j = ix
        · rcases hex with ⟨j, hj, rfl⟩
          have h1 : (((80 + 32 * j : ℕ) : ℤ) - ((320 : ℕ) : ℤ)) % 16 = 0 := by omega
          have h2 : (((80 + 32 * j : ℕ) : ℤ) - ((320 : ℕ) : ℤ)) / 16 = 2 * (j : ℤ) - 15 := by omega
          rw [h2]
          have hcond : -(2 : ℤ) ^ 4 < 2 * (j : ℤ) - 15 ∧ 2 * (j : ℤ) - 15 < (2 : ℤ) ^ 4 ∧ (2 * (j : ℤ) - 15) % 2 ≠ 0 := by omega
          rw [if_pos hcond]
          simp only [h1, decide_true, Bool.true_and]
          have hlhs : decide ((if (2 * (j : ℤ) - 15 + (2 : ℤ) ^ 4 - 1) % 4 = 0 then 1 else 2) ≠ 0) = true := by
            split_ifs <;> decide
          rw [hlhs]; symm; rw [List.any_eq_true]
          exact ⟨(80 + 32 * j, j % 2 == 1), List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, by simp⟩
        · have hrhs : (List.map (fun j => (80 + 32 * j, j % 2 == 1)) (List.range 16)).any (fun pr => decide (pr.1 = ix)) = false := by
            rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
            rcases hA with ⟨pr, hpr, heq⟩; rw [List.mem_map] at hpr; rw [decide_eq_true_eq] at heq
            rcases hpr with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj; exact hex ⟨j, hj, heq⟩
          rw [hrhs, Bool.eq_false_iff]; intro ht
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
          by_cases hcond : -(2 : ℤ) ^ 4 < ((ix : ℤ) - ((320 : ℕ) : ℤ)) / 16 ∧ ((ix : ℤ) - ((320 : ℕ) : ℤ)) / 16 < (2 : ℤ) ^ 4 ∧ (((ix : ℤ) - ((320 : ℕ) : ℤ)) / 16) % 2 ≠ 0
          · set k' := ((ix : ℤ) - ((320 : ℕ) : ℤ)) / 16
            set j : ℕ := ((k' + 15) / 2).toNat
            exact hex ⟨j, by omega, by omega⟩
          · rw [if_neg hcond] at ht; exact ht.2 rfl
      · simp [hd0]
    · intro ix d' _ _ _
      unfold mkH shellSeeds; dsimp only
      set h' : ℤ := (ix : ℤ) - ((320 : ℕ) : ℤ)
      set k0 : ℤ := 2 * ((h' + 16 - 16) / 32) + 1
      have hdist : -16 ≤ h' - 16 * k0 ∧ h' - 16 * k0 ≤ 16 := by unfold k0; omega
      by_cases hwin : -(2 : ℤ) ^ 4 < k0 ∧ k0 < (2 : ℤ) ^ 4 ∧ -14 ≤ h' - 16 * k0 ∧ h' - 16 * k0 ≤ 14
      · set j : ℕ := ((k0 + 15) / 2).toNat
        have hj16 : j < 16 := by unfold j k0; omega
        have hkj : 80 + 32 * j = (16 * k0 + 320).toNat := by unfold j k0; omega
        have hk0_sig : pascalSig (2 ^ 4 - 1) k0 = if j % 2 = 0 then 1 else 2 := by
          rw [pascalSig_pow2_sub_one 4 (by decide)]
          have hc' : -(2 : ℤ) ^ 4 < k0 ∧ k0 < (2 : ℤ) ^ 4 ∧ k0 % 2 ≠ 0 := ⟨hwin.1, hwin.2.1, by unfold k0; omega⟩
          rw [if_pos hc']
          have hmod : ((k0 + (2 : ℤ) ^ 4 - 1) % 4 = 0) ↔ (j % 2 = 0) := by unfold j k0; omega
          by_cases hj2 : j % 2 = 0 <;> simp only [hmod, hj2, ↓reduceIte]
        have hne : pascalSig (2 ^ 4 - 1) k0 ≠ 0 := by rw [hk0_sig]; split_ifs <;> decide
        have hpos_eq : decide (pascalSig (2 ^ 4 - 1) k0 = 2) = (j % 2 == 1) := by
          rw [hk0_sig]; by_cases hj2 : j % 2 = 0
          · have : j % 2 ≠ 1 := by omega
            simp only [hj2, ↓reduceIte, beq_eq_false_iff_ne.mpr this]; decide
          · have : j % 2 = 1 := by omega
            simp only [hj2, ↓reduceIte, beq_iff_eq.mpr this]; decide
        simp only [hne, hwin.2.2.1, hwin.2.2.2, ne_eq, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte, hpos_eq]
        have hsub_j : (ix : ℤ) - ((80 + 32 * j : ℕ) : ℤ) = h' - 16 * k0 := by unfold h'; omega
        cases hv : patchH c (j % 2 == 1) (h' - 16 * k0) d' with
        | true =>
          symm; rw [List.any_eq_true]
          refine ⟨(80 + 32 * j, j % 2 == 1), List.mem_map.mpr ⟨j, List.mem_range.mpr hj16, rfl⟩, ?_⟩
          dsimp only; rw [hsub_j]; exact hv
        | false =>
          symm; rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
          rcases hA with ⟨pr, hpr, hpat⟩; rw [List.mem_map] at hpr
          rcases hpr with ⟨j', hj', rfl⟩; rw [List.mem_range] at hj'
          dsimp only at hpat
          by_cases hjeq : j' = j
          · subst hjeq; rw [hsub_j, hv] at hpat; exact Bool.noConfusion hpat
          · unfold patchH at hpat
            have hnot : ¬ (-14 ≤ (ix : ℤ) - ((80 + 32 * j' : ℕ) : ℤ) ∧ (ix : ℤ) - ((80 + 32 * j' : ℕ) : ℤ) ≤ 14 ∧ d' ≤ 14) := by
              unfold h' at hwin; omega
            rw [if_neg hnot] at hpat; exact Bool.noConfusion hpat
      · have hlhs : (if decide (pascalSig (2 ^ 4 - 1) k0 ≠ 0) && decide (-14 ≤ h' - 16 * k0) && decide (h' - 16 * k0 ≤ 14) then
            patchH c (decide (pascalSig (2 ^ 4 - 1) k0 = 2)) (h' - 16 * k0) d' else false) = false := by
          split_ifs with hcond
          · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            rw [pascalSig_pow2_sub_one 4 (by decide)] at hcond
            by_cases hc' : -(2 : ℤ) ^ 4 < k0 ∧ k0 < (2 : ℤ) ^ 4 ∧ k0 % 2 ≠ 0
            · exact hwin ⟨hc'.1, hc'.2.1, hcond.1.2, hcond.2⟩
            · rw [if_neg hc'] at hcond; exact hcond.1.1 rfl
          · rfl
        rw [hlhs]; symm; rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
        rcases hA with ⟨pr, hpr, hpat⟩; rw [List.mem_map] at hpr
        rcases hpr with ⟨j', hj', rfl⟩; rw [List.mem_range] at hj'
        dsimp only at hpat
        unfold patchH at hpat
        by_cases hc' : -14 ≤ (ix : ℤ) - ((80 + 32 * j' : ℕ) : ℤ) ∧ (ix : ℤ) - ((80 + 32 * j' : ℕ) : ℤ) ≤ 14 ∧ d' ≤ 14
        · exfalso; apply hwin
          have hk0_eq : k0 = 2 * (j' : ℤ) - 15 := by unfold k0 h'; omega
          exact ⟨by omega, by omega, by unfold h'; omega, by unfold h'; omega⟩
        · rw [if_neg hc'] at hpat; exact Bool.noConfusion hpat
    · intro _ _ _ _ hall; simp [stripAllowed] at hall
    · intro _ _ _ _ hall; simp [stripAllowed] at hall
  have hm_sh16 : StripBitMatches false 320 640
      (stripEvolve c false (mkB 4) (mkH 4) 16).1 (stripEvolve c false (mkB 4) (mkH 4) 16).2
      (iterStripBits c false 320 640 16 sh0) := by
    have hstep : ∀ (st0 : ℕ × ℕ), StripBitMatches false 320 640 (mkB 4) (mkH 4) st0 →
        ∀ s ≤ 16, StripBitMatches false 320 640
          (stripEvolve c false (mkB 4) (mkH 4) s).1 (stripEvolve c false (mkB 4) (mkH 4) s).2
          (iterStripBits c false 320 640 s st0) := by
      intro st0 hm0 s hs
      induction s with
      | zero =>
        dsimp only [stripEvolve, iterStripBits]
        exact hm0
      | succ s ih =>
        have hiter : iterStripBits c false 320 640 (s + 1) st0 =
            stepStripBits c false 320 640 (iterStripBits c false 320 640 s st0) := by
          have := iterStripBits_add c false 320 640 s 1 st0; simpa [iterStripBits] using this
        rw [hiter]
        apply stepStripBits_sound hc false (by decide) (by decide) (by decide) (ih (by omega))
        intro h' d' hb'
        obtain ⟨u, hu, _, h2'⟩ := strip_B_reach hc false (mkB 4) (mkH 4)
          (fun x => -240 ≤ x ∧ x ≤ 240)
          (fun h1 d1 hb1 => by
            unfold mkB at hb1; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1
            have := pascalSig_supp _ _ hb1.2
            exact ⟨hb1.1.1, by omega, by omega⟩) s h' d' hb'
        rw [abs_le] at h2'; rcases hc with rfl | rfl <;> omega
    exact hstep sh0 hm_sh0 16 le_rfl
  -- Unpack `shCutOk` from `barrier2_verified` / `barrier3_verified`
  have hbar : checkBarrier c = true := by rcases hc with rfl | rfl; exact barrier2_verified; exact barrier3_verified
  unfold checkBarrier at hbar; simp only [Bool.and_eq_true] at hbar
  have hcut := hbar.2
  clear hbar
  have hd_mem : d ∈ ([6, 7, 8] : List ℕ) := by interval_cases d <;> decide
  have h1 := List.all_eq_true.mp hcut d hd_mem
  clear hcut
  set bound256 : ℕ := if c == 2 then 256 else 256 - d
  have hh0_a := abs_le.mp hh0_bnd
  set i0 : ℕ := (h0 + (bound256 : ℤ)).toNat
  have hi0_lt : i0 < 2 * bound256 + 1 := by
    unfold i0 bound256; rcases hc with rfl | rfl <;> simp only [beq_self_eq_true, show (3 == 2) = false by decide, ↓reduceIte, Bool.false_eq_true] at hh0_a ⊢ <;> omega
  have h2 := List.all_eq_true.mp h1 i0 (List.mem_range.mpr hi0_lt)
  clear h1
  set ix0 : ℕ := 320 - bound256 + i0
  have hix0_eq : (ix0 : ℤ) - ((320 : ℕ) : ℤ) = h0 := by
    unfold ix0 i0 bound256; rcases hc with rfl | rfl <;> simp only [beq_self_eq_true, show (3 == 2) = false by decide, ↓reduceIte, Bool.false_eq_true] at hh0_a ⊢ <;> omega
  have hpar_ok : ¬ ((c == 3) = true ∧ ((d + ix0) % 2 != 0) = true) := by
    rintro ⟨hc3, hmod⟩
    rcases hc with rfl | rfl
    · exact Bool.noConfusion hc3
    · have hp3 := hh0_par rfl
      simp only [bne_iff_ne, ne_eq] at hmod
      omega
  rw [if_neg hpar_ok] at h2
  set ed : Bool × ℕ × ℕ := (decide (0 ≤ dh), dh.natAbs, dd)
  have hed_mem : ed ∈ (if (c == 2) = true then
      [(true, 1, 2), (false, 1, 2), (true, 2, 1), (false, 2, 1)]
      else [(true, 3, 1), (true, 1, 3), (false, 1, 3), (false, 3, 1)]) := by
    unfold ed
    rcases hstep with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
                      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> decide
  have h3 := List.all_eq_true.mp h2 ed hed_mem
  clear h2
  have hgt8 : ¬ (d + dd ≤ 8) := by omega
  simp only [ed, hgt8, ↓reduceIte, Bool.or_eq_true] at h3
  set ix1 : ℕ := if decide (0 ≤ dh) then ix0 + dh.natAbs else ix0 - dh.natAbs
  have hix0_bnd : 64 ≤ ix0 ∧ ix0 ≤ 576 := by
    rcases hc with rfl | rfl <;> simp only [↓reduceIte, show ¬(3 = 2) by decide] at hh0_a <;> omega
  have hix1_le : ix1 ≤ 640 := by unfold ix1; split_ifs <;> omega
  have hix1_eq : (ix1 : ℤ) - ((320 : ℕ) : ℤ) = h0 + dh := by
    unfold ix1
    by_cases hdh0 : 0 ≤ dh
    · simp only [hdh0, decide_true, ↓reduceIte]; omega
    · simp only [hdh0, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  have hm0' := (hm_sh16.2 ix0 d (by omega) (by omega)).2
  have hm1' := (hm_sh16.2 ix1 (d + dd) hix1_le hdh_bnd.2.2).2
  rw [hix0_eq] at hm0'
  rw [hix1_eq] at hm1'
  have hpitch : 640 + 8 = 648 := rfl
  rw [hpitch] at hm0' hm1'
  dsimp only [sh0, shellSeeds] at hm0' hm1'
  rw [hm0', hm1'] at h3
  exact h3

/-- Fact 2: On any knight edge crossing `depth T ≤ 8` to `depth T > 8`, at least one endpoint is in `(baseBH T).2`! -/
lemma exterior_cut_edge {k : ℕ} (hk : 8 ≤ k) (p : Cell) (hp : depth (2 ^ k) p ≤ 8)
    (d : Cell) (hd : d ∈ knightList) (hq : 8 < depth (2 ^ k) (p + d)) :
    (baseBH (2 ^ k)).2 p = true ∨ (baseBH (2 ^ k)).2 (p + d) = true := by
  set T : ℕ := 2 ^ k
  have hT256 : 256 ≤ T := by unfold T; exact le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) hk)
  have hd_bnd := knight_delta hd
  have hdx := abs_le.mp hd_bnd.1
  have hdy := abs_le.mp hd_bnd.2.1
  have hdep_ge : 6 ≤ depth T p := by have := (depth_step hd (T := T) (p := p)).1; omega
  -- Helper for axial face `0 ≤ x`, `2*T - x = depth T p`, `|y| ≤ T`:
  have haxial_cut : ∀ (x y dx dy : ℤ), (dx, dy) ∈ knightList →
      0 ≤ x → 6 ≤ 2 * (T : ℤ) - x → 2 * (T : ℤ) - x ≤ 8 → |y| ≤ (T : ℤ) →
      8 < 2 * (T : ℤ) - (x + dx) →
      (baseBH T).2 (x, y) = true ∨ (baseBH T).2 (x + dx, y + dy) = true := by
    intro x y dx dy hkm hx hd6 hd8 hy hgt8
    set dep : ℕ := (2 * (T : ℤ) - x).toNat
    have hdepz : (dep : ℤ) = 2 * (T : ℤ) - x := by unfold dep; omega
    set dd : ℕ := (-dx).toNat
    have hddz : (dd : ℤ) = -dx := by
      have := abs_le.mp (knight_delta hkm).1; unfold dd; omega
    have hstep : (2 = 2 ∧ ((dy = 1 ∧ dd = 2) ∨ (dy = -1 ∧ dd = 2) ∨ (dy = 2 ∧ dd = 1) ∨ (dy = -2 ∧ dd = 1))) ∨
        (2 = 3 ∧ ((dy = 3 ∧ dd = 1) ∨ (dy = 1 ∧ dd = 3) ∨ (dy = -1 ∧ dd = 3) ∨ (dy = -3 ∧ dd = 1))) := by
      left; refine ⟨rfl, ?_⟩
      simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hkm
      rcases hkm with h | h | h | h | h | h | h | h <;>
        (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; try (exfalso; omega))
      · right; right; left; exact ⟨rfl, by unfold dd; decide⟩
      · left; exact ⟨rfl, by unfold dd; decide⟩
      · right; left; exact ⟨rfl, by unfold dd; decide⟩
      · right; right; right; exact ⟨rfl, by unfold dd; decide⟩
    have hcut := strip_cut_edge (Or.inl rfl) hk (d := dep) (by omega) (by omega) (h := y)
      (by simp only [↓reduceIte]; exact hy) (fun h => by omega) (dh := dy) (dd := dd) (by omega) hstep
    rw [(strip_base_bridge (Or.inl rfl) T (y, dep)).2,
        (strip_base_bridge (Or.inl rfl) T (y + dy, dep + dd)).2] at hcut
    unfold baseStripH at hcut
    have hdd14 : dep + dd ≤ 14 := by have := abs_le.mp (knight_delta hkm).1; omega
    simp only [↓reduceIte, show dep ≤ 14 by omega, hdd14, decide_true, Bool.true_and] at hcut
    have e1 : 2 * (T : ℤ) - (dep : ℤ) = x := by omega
    have e2 : 2 * (T : ℤ) - ((dep + dd : ℕ) : ℤ) = x + dx := by push_cast; omega
    rw [e1, e2] at hcut
    exact hcut
  -- Helper for diagonal face `x ≤ 0, 0 ≤ y`, `3*T + x - y ∈ [6..8]`, `|x + y| ≤ T - dep`:
  have hdiag_cut : ∀ (x y dx dy : ℤ), (dx, dy) ∈ knightList →
      x ≤ 0 → 0 ≤ y → 6 ≤ 3 * (T : ℤ) + x - y → 3 * (T : ℤ) + x - y ≤ 8 →
      |x + y| ≤ (T : ℤ) - (3 * (T : ℤ) + x - y) →
      8 < 3 * (T : ℤ) + (x + dx) - (y + dy) →
      (baseBH T).2 (x, y) = true ∨ (baseBH T).2 (x + dx, y + dy) = true := by
    intro x y dx dy hkm hx hy hd6 hd8 hhb hgt8
    set dep : ℕ := (3 * (T : ℤ) + x - y).toNat
    have hdepz : (dep : ℤ) = 3 * (T : ℤ) + x - y := by unfold dep; omega
    set dd : ℕ := (dx - dy).toNat
    have hddz : (dd : ℤ) = dx - dy := by unfold dd; omega
    have hTeven : (T : ℤ) % 2 = 0 := by
      have : 2 ∣ T := by unfold T; exact dvd_pow_self 2 (by omega)
      rcases this with ⟨q, hq⟩; push_cast [hq]; omega
    have hstep : (3 = 2 ∧ ((dx + dy = 1 ∧ dd = 2) ∨ (dx + dy = -1 ∧ dd = 2) ∨ (dx + dy = 2 ∧ dd = 1) ∨ (dx + dy = -2 ∧ dd = 1))) ∨
        (3 = 3 ∧ ((dx + dy = 3 ∧ dd = 1) ∨ (dx + dy = 1 ∧ dd = 3) ∨ (dx + dy = -1 ∧ dd = 3) ∨ (dx + dy = -3 ∧ dd = 1))) := by
      right; refine ⟨rfl, ?_⟩
      simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hkm
      rcases hkm with h | h | h | h | h | h | h | h <;>
        (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; try (exfalso; omega))
      · left; exact ⟨by ring, by unfold dd; decide⟩
      · right; right; right; exact ⟨by ring, by unfold dd; decide⟩
      · right; right; left; exact ⟨by ring, by unfold dd; decide⟩
      · right; left; exact ⟨by ring, by unfold dd; decide⟩
    have hcut := strip_cut_edge (Or.inr rfl) hk (d := dep) (by omega) (by omega) (h := x + y)
      (by simp only [show ¬(3 = 2) by decide, ↓reduceIte]; unfold T at hhb hdepz; omega) (fun _ => by omega) (dh := dx + dy) (dd := dd) (by omega) hstep
    rw [(strip_base_bridge (Or.inr rfl) T (x + y, dep)).2,
        (strip_base_bridge (Or.inr rfl) T (x + y + (dx + dy), dep + dd)).2] at hcut
    unfold baseStripH at hcut
    have hdd14 : dep + dd ≤ 14 := by have := (knight_delta hkm).2.2; have := abs_le.mp (knight_delta hkm).1; have := abs_le.mp (knight_delta hkm).2.1; omega
    have hp1 : (x + y + (dep : ℤ) - 3 * (T : ℤ)) % 2 = 0 := by omega
    have hp2 : (x + y + (dx + dy) + ((dep + dd : ℕ) : ℤ) - 3 * (T : ℤ)) % 2 = 0 := by push_cast; omega
    simp only [show ¬(3 = 2) by decide, ↓reduceIte, show dep ≤ 14 by omega, hdd14, hp1, hp2, decide_true, Bool.true_and] at hcut
    have e1 : ((x + y + (dep : ℤ) - 3 * (T : ℤ)) / 2, (x + y - (dep : ℤ) + 3 * (T : ℤ)) / 2) = (x, y) := by
      apply Prod.ext <;> omega
    have e2 : ((x + y + (dx + dy) + ((dep + dd : ℕ) : ℤ) - 3 * (T : ℤ)) / 2,
               (x + y + (dx + dy) - ((dep + dd : ℕ) : ℤ) + 3 * (T : ℤ)) / 2) = (x + dx, y + dy) := by
      apply Prod.ext <;> (push_cast; omega)
    rw [e1, e2] at hcut
    exact hcut
  -- Dispatch on which face attains `depth T p`!
  rcases p with ⟨x, y⟩
  rcases d with ⟨dx, dy⟩
  have hq1 : 8 < 2 * (T : ℤ) - |x + dx| := by unfold depth at hq; simp only [Prod.fst_add] at hq; omega
  have hq2 : 8 < 2 * (T : ℤ) - |y + dy| := by unfold depth at hq; simp only [Prod.snd_add] at hq; omega
  have hq3 : 8 < 3 * (T : ℤ) - |x + dx| - |y + dy| := by unfold depth at hq; simp only [Prod.fst_add, Prod.snd_add] at hq; omega
  have hmem_nx : (-dx, dy) ∈ knightList := by
    simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h | h | h | h | h | h | h <;> (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; decide)
  have hmem_ny : (dx, -dy) ∈ knightList := by
    simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h | h | h | h | h | h | h <;> (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; decide)
  have hmem_nxy : (-dx, -dy) ∈ knightList := by
    simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h | h | h | h | h | h | h <;> (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; decide)
  have hmem_sw : (dy, dx) ∈ knightList := by
    simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h | h | h | h | h | h | h <;> (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; decide)
  have hmem_swnx : (-dy, dx) ∈ knightList := by
    simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h | h | h | h | h | h | h <;> (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; decide)
  by_cases c1 : 2 * (T : ℤ) - |x| ≤ 2 * (T : ℤ) - |y| ∧ 2 * (T : ℤ) - |x| ≤ 3 * (T : ℤ) - |x| - |y|
  · have hdx_dep : depth T (x, y) = 2 * (T : ℤ) - |x| := by unfold depth; simp only [min_def]; split_ifs <;> omega
    have hyT : |y| ≤ (T : ℤ) := by omega
    by_cases hxp : 0 ≤ x
    · have habs : |x| = x := abs_of_nonneg hxp
      have habs2 : |x + dx| = x + dx := abs_of_nonneg (by omega)
      exact haxial_cut x y dx dy hd hxp (by omega) (by omega) hyT (by omega)
    · have habs : |x| = -x := abs_of_neg (by omega)
      have habs2 : |x + dx| = -(x + dx) := abs_of_neg (by omega)
      have hres := haxial_cut (-x) y (-dx) dy hmem_nx (by omega) (by omega) (by omega) hyT (by omega)
      have h1 : (-x + -dx, y + dy) = (-(x + dx), y + dy) := by apply Prod.ext <;> ring
      rw [h1, (baseBH_nx T x y).2, (baseBH_nx T (x + dx) (y + dy)).2] at hres
      exact hres
  · by_cases c2 : 2 * (T : ℤ) - |y| ≤ 2 * (T : ℤ) - |x| ∧ 2 * (T : ℤ) - |y| ≤ 3 * (T : ℤ) - |x| - |y|
    · have hdy_dep : depth T (x, y) = 2 * (T : ℤ) - |y| := by unfold depth; simp only [min_def]; split_ifs <;> omega
      have hxT : |x| ≤ (T : ℤ) := by omega
      by_cases hyp : 0 ≤ y
      · have habs : |y| = y := abs_of_nonneg hyp
        have habs2 : |y + dy| = y + dy := abs_of_nonneg (by omega)
        have hres := haxial_cut y x dy dx hmem_sw hyp (by omega) (by omega) hxT (by omega)
        rw [(baseBH_sw T x y).2, (baseBH_sw T (x + dx) (y + dy)).2] at hres
        exact hres
      · have habs : |y| = -y := abs_of_neg (by omega)
        have habs2 : |y + dy| = -(y + dy) := abs_of_neg (by omega)
        have hres := haxial_cut (-y) x (-dy) dx hmem_swnx (by omega) (by omega) (by omega) hxT (by omega)
        have h1 : (-y + -dy, x + dx) = (-(y + dy), x + dx) := by apply Prod.ext <;> ring
        rw [h1, (baseBH_nx T y x).2, (baseBH_nx T (y + dy) (x + dx)).2,
            (baseBH_sw T x y).2, (baseBH_sw T (x + dx) (y + dy)).2] at hres
        exact hres
    · -- Diagonal face attains minimum!
      have hd_dep : depth T (x, y) = 3 * (T : ℤ) - |x| - |y| := by unfold depth; simp only [min_def]; split_ifs <;> omega
      have hxT : (T : ℤ) ≤ |x| := by omega
      have hyT : (T : ℤ) ≤ |y| := by omega
      by_cases hxp : x ≤ 0 <;> by_cases hyp : 0 ≤ y
      · have hx1 : |x| = -x := abs_of_nonpos hxp
        have hy1 : |y| = y := abs_of_nonneg hyp
        have hx2 : |x + dx| = -(x + dx) := abs_of_nonpos (by omega)
        have hy2 : |y + dy| = y + dy := abs_of_nonneg (by omega)
        exact hdiag_cut x y dx dy hd hxp hyp (by omega) (by omega) (by rw [abs_le]; omega) (by omega)
      · have hx1 : |x| = -x := abs_of_nonpos hxp
        have hy1 : |y| = -y := abs_of_neg (by omega)
        have hx2 : |x + dx| = -(x + dx) := abs_of_nonpos (by omega)
        have hy2 : |y + dy| = -(y + dy) := abs_of_neg (by omega)
        have hres := hdiag_cut x (-y) dx (-dy) hmem_ny hxp (by omega) (by omega) (by omega)
          (by rw [abs_le]; omega) (by omega)
        have h1 : (x + dx, -y + -dy) = (x + dx, -(y + dy)) := by apply Prod.ext <;> ring
        rw [h1, (baseBH_ny T x y).2, (baseBH_ny T (x + dx) (y + dy)).2] at hres
        exact hres
      · have hx1 : |x| = x := abs_of_pos (by omega)
        have hy1 : |y| = y := abs_of_nonneg hyp
        have hx2 : |x + dx| = x + dx := abs_of_pos (by omega)
        have hy2 : |y + dy| = y + dy := abs_of_nonneg (by omega)
        have hres := hdiag_cut (-x) y (-dx) dy hmem_nx (by omega) hyp (by omega) (by omega)
          (by rw [abs_le]; omega) (by omega)
        have h1 : (-x + -dx, y + dy) = (-(x + dx), y + dy) := by apply Prod.ext <;> ring
        rw [h1, (baseBH_nx T x y).2, (baseBH_nx T (x + dx) (y + dy)).2] at hres
        exact hres
      · have hx1 : |x| = x := abs_of_pos (by omega)
        have hy1 : |y| = -y := abs_of_neg (by omega)
        have hx2 : |x + dx| = x + dx := abs_of_pos (by omega)
        have hy2 : |y + dy| = -(y + dy) := abs_of_neg (by omega)
        have hres := hdiag_cut (-x) (-y) (-dx) (-dy) hmem_nxy (by omega) (by omega) (by omega) (by omega)
          (by rw [abs_le]; omega) (by omega)
        have h1 : (-x + -dx, -y + -dy) = (-(x + dx), -(y + dy)) := by apply Prod.ext <;> ring
        rw [h1, (baseBH_ny T (-x) y).2, (baseBH_nx T x y).2,
            (baseBH_ny T (-(x + dx)) (y + dy)).2, (baseBH_nx T (x + dx) (y + dy)).2] at hres
        exact hres

/-- Actual evolution equals virtual 8-tip evolution on the exterior `depth T p ≤ 8` for all `s`! -/
lemma actual_eq_virt_exterior {k : ℕ} (hk : 8 ≤ k) :
    ∀ s p, depth (2 ^ k) p ≤ 8 →
      (baseBH (2 ^ k + s)).1 p = (virtBH (2 ^ k) s).1 p ∧
      (baseBH (2 ^ k + s)).2 p = (virtBH (2 ^ k) s).2 p := by
  set T : ℕ := 2 ^ k
  intro s
  induction s with
  | zero =>
    intro p hdep
    dsimp only [virtBH, evolve]
    rw [Nat.add_zero]
    exact ⟨exterior_births_eq_tips hk p (by unfold T at hdep; omega), rfl⟩
  | succ s ih =>
    intro p hdep
    have hshift : baseBH (T + (s + 1)) =
        (stepB (baseBH (T + s)).1 (baseBH (T + s)).2,
         stepH (baseBH (T + s)).1 (baseBH (T + s)).2) := by
      rw [← Nat.add_assoc]; rfl
    rw [hshift]
    dsimp only [virtBH, evolve]
    by_cases hs0 : s = 0
    · subst hs0
      simp only [Nat.add_zero, evolve]
      have hnbr : ∀ d ∈ knightList, (baseBH T).1 (p + d) = tipB T (p + d) := fun d hd =>
        exterior_births_eq_tips hk (p + d) (by have := (depth_step hd (T := T) (p := p)).1; unfold T at hdep this; omega)
      have hcnt : hitCount (baseBH T).1 p = hitCount (tipB T) p := by
        unfold hitCount; congr 1; exact List.filter_congr hnbr
      have hany : knightList.any (fun d => (baseBH T).1 (p + d)) =
          knightList.any (fun d => tipB T (p + d)) := list_any_eq_of_mem hnbr
      exact ⟨by unfold stepB; rw [hcnt], by unfold stepH; rw [hany]⟩
    · have hs1 : 1 ≤ s := by omega
      by_cases hH0 : (baseBH T).2 p = true
      · have hb_H : (baseBH (T + s)).2 p = true := evolve_H_mono _ _ (by omega) p hH0
        have hv_H : (virtBH T s).2 p = true := by
          unfold virtBH; exact evolve_H_mono (tipB T) (baseBH T).2 (Nat.zero_le s) p hH0
        unfold virtBH at hv_H
        constructor
        · unfold stepB; simp [hb_H, hv_H]
        · unfold stepH; simp [hb_H, hv_H]
      · have hH0f : (baseBH T).2 p = false := by cases hv : (baseBH T).2 p <;> simp_all
        have hnbr : ∀ d ∈ knightList, (baseBH (T + s)).1 (p + d) = (virtBH T s).1 (p + d) := by
          intro d hd
          by_cases hq8 : depth T (p + d) ≤ 8
          · exact (ih (p + d) hq8).1
          · have hcut := exterior_cut_edge hk p (by unfold T at hdep; exact hdep) d hd (by unfold T at hq8; omega)
            rcases hcut with hpT | hqT
            · rw [hH0f] at hpT; exact Bool.noConfusion hpT
            · have hb0 : (baseBH (T + s)).1 (p + d) = false :=
                evolve_B_false_of_H originB originB (t := T) (u := T + s) (by omega) (p + d) hqT
              have hv0 : (virtBH T s).1 (p + d) = false := by
                unfold virtBH
                exact evolve_B_false_of_H (tipB T) (baseBH T).2 (t := 0) (u := s) (by omega) (p + d) hqT
              exact hb0.trans hv0.symm
        have hcnt : hitCount (baseBH (T + s)).1 p = hitCount (virtBH T s).1 p := by
          unfold hitCount; congr 1; exact List.filter_congr hnbr
        have hany : knightList.any (fun d => (baseBH (T + s)).1 (p + d)) =
            knightList.any (fun d => (virtBH T s).1 (p + d)) := list_any_eq_of_mem hnbr
        have hHp := (ih p hdep).2
        unfold virtBH at hcnt hany hHp
        exact ⟨by unfold stepB; rw [hcnt, hHp], by unfold stepH; rw [hany, hHp]⟩

lemma virtB_in_tips (T : ℕ) :
    ∀ s q, (virtBH T s).1 q = true →
      ∃ m ∈ knightList, inD s (q - ((T : ℤ) * m.1, (T : ℤ) * m.2)) := by
  intro s
  induction s with
  | zero =>
    intro q hq
    unfold virtBH evolve tipB at hq
    rw [List.any_eq_true] at hq
    rcases hq with ⟨m, hm, heq⟩
    rw [decide_eq_true_eq] at heq
    refine ⟨m, hm, ?_⟩
    rw [heq, sub_self]; unfold inD; decide
  | succ s ih =>
    intro q hq
    change (!((virtBH T s).2 q) && decide (hitCount (virtBH T s).1 q = 1)) = true at hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    have hpos : 0 < (knightList.filter (fun d => (virtBH T s).1 (q + d))).length := by
      unfold hitCount at hq; omega
    obtain ⟨d, hd⟩ := List.exists_mem_of_length_pos hpos
    rw [List.mem_filter] at hd
    obtain ⟨m, hm, hD⟩ := ih (q + d) hd.2
    refine ⟨m, hm, ?_⟩
    have hstep := inD_step hD (knightList_neg hd.1)
    have heq : (q + d - ((T : ℤ) * m.1, (T : ℤ) * m.2)) + (-d) = q - ((T : ℤ) * m.1, (T : ℤ) * m.2) := by abel
    rwa [heq] at hstep

/-- Virtual 8-tip evolution agrees with single-tip `copyBH T` on `D_s` for all `3 * s < T`! -/
lemma virt_eq_copy (T : ℕ) :
    ∀ s, 3 * s < T → ∀ p : Cell, inD s p →
      (virtBH T s).1 (p + (2 * (T : ℤ), (T : ℤ))) = (copyBH T s).1 p ∧
      (virtBH T s).2 (p + (2 * (T : ℤ), (T : ℤ))) = (copyBH T s).2 p := by
  intro s hs
  induction s with
  | zero =>
    intro p hp
    have hp0 : p = (0, 0) := by
      obtain ⟨h1, h2, _⟩ := hp
      simp only [Nat.cast_zero, mul_zero, abs_nonpos_iff] at h1 h2
      exact Prod.ext h1 h2
    subst hp0
    dsimp only [virtBH, copyBH, evolve, originB]
    have hz : ((0 : ℤ), (0 : ℤ)) + (2 * (T : ℤ), (T : ℤ)) = (2 * (T : ℤ), (T : ℤ)) := by simp
    rw [hz]
    refine ⟨?_, rfl⟩
    unfold tipB; rw [decide_eq_true rfl, List.any_eq_true]
    exact ⟨(2, 1), by decide, decide_eq_true (by apply Prod.ext <;> dsimp only <;> ring)⟩
  | succ s ih =>
    intro p hp
    have ihs := ih (by omega)
    have hnbr : ∀ d ∈ knightList,
        (virtBH T s).1 (p + (2 * (T : ℤ), (T : ℤ)) + d) = (copyBH T s).1 (p + d) := by
      intro d hd
      have hcomm : p + (2 * (T : ℤ), (T : ℤ)) + d = (p + d) + (2 * (T : ℤ), (T : ℤ)) := by abel
      rw [hcomm]
      by_cases hD : inD s (p + d)
      · exact (ihs (p + d) hD).1
      · have hc0 : (copyBH T s).1 (p + d) = false := by
          cases hv : (copyBH T s).1 (p + d) with | false => rfl | true => exact (hD (copyB_inD T s _ hv)).elim
        have hv0 : (virtBH T s).1 ((p + d) + (2 * (T : ℤ), (T : ℤ))) = false := by
          cases hv : (virtBH T s).1 ((p + d) + (2 * (T : ℤ), (T : ℤ))) with
          | false => rfl
          | true =>
            exfalso
            obtain ⟨m, hm, hmD⟩ := virtB_in_tips T s _ hv
            by_cases hm21 : m = (2, 1)
            · subst hm21
              apply hD
              have heq : (p + d) + (2 * (T : ℤ), (T : ℤ)) - ((T : ℤ) * 2, (T : ℤ) * 1) = p + d := by
                apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
              rwa [heq] at hmD
            · -- Any other tip `m ≠ (2, 1)` has `|2 - m.1| + |1 - m.2| ≥ 2`, contradicting `3*(s+1) < T`!
              have hsep : (2 : ℤ) ≤ |2 - m.1| + |1 - m.2| := by
                simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact (hm21 rfl).elim
                all_goals decide
              have hp2 := inD_step hp hd
              have h1 := hp2.2.2
              have h2 := hmD.2.2
              have htri1 : |(T : ℤ) * (2 - m.1)| ≤ |(p + d).1| + |((p + d) + (2 * (T : ℤ), (T : ℤ)) - ((T : ℤ) * m.1, (T : ℤ) * m.2)).1| := by
                have heq : (T : ℤ) * (2 - m.1) = ((p + d) + (2 * (T : ℤ), (T : ℤ)) - ((T : ℤ) * m.1, (T : ℤ) * m.2)).1 - (p + d).1 := by
                  simp only [Prod.fst_add, Prod.fst_sub]; ring
                rw [heq]; calc |((p + d) + (2 * (T : ℤ), (T : ℤ)) - ((T : ℤ) * m.1, (T : ℤ) * m.2)).1 - (p + d).1|
                    ≤ |((p + d) + (2 * (T : ℤ), (T : ℤ)) - ((T : ℤ) * m.1, (T : ℤ) * m.2)).1| + |(p + d).1| := abs_sub _ _
                  _ = |(p + d).1| + _ := add_comm _ _
              have htri2 : |(T : ℤ) * (1 - m.2)| ≤ |(p + d).2| + |((p + d) + (2 * (T : ℤ), (T : ℤ)) - ((T : ℤ) * m.1, (T : ℤ) * m.2)).2| := by
                have heq : (T : ℤ) * (1 - m.2) = ((p + d) + (2 * (T : ℤ), (T : ℤ)) - ((T : ℤ) * m.1, (T : ℤ) * m.2)).2 - (p + d).2 := by
                  simp only [Prod.snd_add, Prod.snd_sub]; ring
                rw [heq]; calc |((p + d) + (2 * (T : ℤ), (T : ℤ)) - ((T : ℤ) * m.1, (T : ℤ) * m.2)).2 - (p + d).2|
                    ≤ |((p + d) + (2 * (T : ℤ), (T : ℤ)) - ((T : ℤ) * m.1, (T : ℤ) * m.2)).2| + |(p + d).2| := abs_sub _ _
                  _ = |(p + d).2| + _ := add_comm _ _
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg T)] at htri1 htri2
              have hsum : 2 * (T : ℤ) ≤ |(T : ℤ)| * |2 - m.1| + |(T : ℤ)| * |1 - m.2| := by
                rw [abs_of_nonneg (Nat.cast_nonneg T)]; nlinarith
              rw [abs_of_nonneg (Nat.cast_nonneg T)] at hsum
              push_cast at h1 h2; omega
        exact hv0.trans hc0.symm
    have hHp : (virtBH T s).2 (p + (2 * (T : ℤ), (T : ℤ))) = (copyBH T s).2 p := by
      by_cases hD : inD s p
      · exact (ihs p hD).2
      · -- `p ∉ D_s`: check no tip `m` can touch `p + (2T, T)` in `s` steps!
        have hrecV : ∀ u, u ≤ s → (virtBH T u).2 (p + (2 * (T : ℤ), (T : ℤ))) = (baseBH T).2 (p + (2 * (T : ℤ), (T : ℤ))) := by
          intro u hu
          induction u with
          | zero => rfl
          | succ u ihu =>
            have hany0 : knightList.any (fun d => (virtBH T u).1 (p + (2 * (T : ℤ), (T : ℤ)) + d)) = false := by
              rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
              rcases hA with ⟨d, hd, hbd⟩
              obtain ⟨m, hm, hmD⟩ := virtB_in_tips T u _ hbd
              by_cases hm21 : m = (2, 1)
              · subst hm21
                have heq : p + (2 * (T : ℤ), (T : ℤ)) + d - ((T : ℤ) * 2, (T : ℤ) * 1) = p + d := by
                  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
                rw [heq] at hmD
                have hst := inD_step hmD (knightList_neg hd)
                have heq2 : (p + d) + (-d) = p := by abel
                rw [heq2] at hst
                apply hD
                exact ⟨by have := hst.1; omega, by have := hst.2.1; omega, by have := hst.2.2; omega⟩
              · have hsep : (2 : ℤ) ≤ |2 - m.1| + |1 - m.2| := by
                  simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hm
                  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact (hm21 rfl).elim
                  all_goals decide
                have hp2 := inD_step hp hd
                have h1 := hp2.2.2
                have h2 := hmD.2.2
                have htri1 : (T : ℤ) * |2 - m.1| ≤ |(p + d).1| + |(p + (2 * (T : ℤ), (T : ℤ)) + d - ((T : ℤ) * m.1, (T : ℤ) * m.2)).1| := by
                  have heq : (T : ℤ) * (2 - m.1) = (p + (2 * (T : ℤ), (T : ℤ)) + d - ((T : ℤ) * m.1, (T : ℤ) * m.2)).1 - (p + d).1 := by
                    simp only [Prod.fst_add, Prod.fst_sub]; ring
                  calc (T : ℤ) * |2 - m.1| = |(T : ℤ)| * |2 - m.1| := congrArg (· * |2 - m.1|) (abs_of_nonneg (Nat.cast_nonneg T : (0 : ℤ) ≤ T)).symm
                    _ = |(T : ℤ) * (2 - m.1)| := (abs_mul _ _).symm
                    _ = |(p + (2 * (T : ℤ), (T : ℤ)) + d - ((T : ℤ) * m.1, (T : ℤ) * m.2)).1 - (p + d).1| := by rw [heq]
                    _ ≤ |(p + (2 * (T : ℤ), (T : ℤ)) + d - ((T : ℤ) * m.1, (T : ℤ) * m.2)).1| + |(p + d).1| := abs_sub _ _
                    _ = _ := add_comm _ _
                have htri2 : (T : ℤ) * |1 - m.2| ≤ |(p + d).2| + |(p + (2 * (T : ℤ), (T : ℤ)) + d - ((T : ℤ) * m.1, (T : ℤ) * m.2)).2| := by
                  have heq : (T : ℤ) * (1 - m.2) = (p + (2 * (T : ℤ), (T : ℤ)) + d - ((T : ℤ) * m.1, (T : ℤ) * m.2)).2 - (p + d).2 := by
                    simp only [Prod.snd_add, Prod.snd_sub]; ring
                  calc (T : ℤ) * |1 - m.2| = |(T : ℤ)| * |1 - m.2| := congrArg (· * |1 - m.2|) (abs_of_nonneg (Nat.cast_nonneg T : (0 : ℤ) ≤ T)).symm
                    _ = |(T : ℤ) * (1 - m.2)| := (abs_mul _ _).symm
                    _ = |(p + (2 * (T : ℤ), (T : ℤ)) + d - ((T : ℤ) * m.1, (T : ℤ) * m.2)).2 - (p + d).2| := by rw [heq]
                    _ ≤ |(p + (2 * (T : ℤ), (T : ℤ)) + d - ((T : ℤ) * m.1, (T : ℤ) * m.2)).2| + |(p + d).2| := abs_sub _ _
                    _ = _ := add_comm _ _
                push_cast at h1 h2; nlinarith
            change ((virtBH T u).2 (p + (2 * (T : ℤ), (T : ℤ))) || knightList.any (fun d => (virtBH T u).1 (p + (2 * (T : ℤ), (T : ℤ)) + d))) = _
            rw [ihu (by omega), hany0, Bool.or_false]
        have hrecC : ∀ u, u ≤ s → (copyBH T u).2 p = (baseBH T).2 (p + (2 * (T : ℤ), (T : ℤ))) := by
          intro u hu
          induction u with
          | zero => rfl
          | succ u ihu =>
            have hany0 : knightList.any (fun d => (copyBH T u).1 (p + d)) = false := by
              rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
              rcases hA with ⟨d, hd, hbd⟩
              have hst := inD_step (copyB_inD T u _ hbd) (knightList_neg hd)
              have heq2 : (p + d) + (-d) = p := by abel
              rw [heq2] at hst
              apply hD
              exact ⟨by have := hst.1; omega, by have := hst.2.1; omega, by have := hst.2.2; omega⟩
            change ((copyBH T u).2 p || knightList.any (fun d => (copyBH T u).1 (p + d))) = _
            rw [ihu (by omega), hany0, Bool.or_false]
        rw [hrecV s le_rfl, hrecC s le_rfl]
    have hcnt : hitCount (virtBH T s).1 (p + (2 * (T : ℤ), (T : ℤ))) = hitCount (copyBH T s).1 p := by
      unfold hitCount; congr 1; exact List.filter_congr hnbr
    have hany : knightList.any (fun d => (virtBH T s).1 (p + (2 * (T : ℤ), (T : ℤ)) + d)) =
        knightList.any (fun d => (copyBH T s).1 (p + d)) := list_any_eq_of_mem hnbr
    constructor
    · change (!((virtBH T s).2 (p + (2 * (T : ℤ), (T : ℤ)))) && decide (hitCount (virtBH T s).1 (p + (2 * (T : ℤ), (T : ℤ))) = 1)) =
        (!((copyBH T s).2 p) && decide (hitCount (copyBH T s).1 p = 1))
      rw [hcnt, hHp]
    · change ((virtBH T s).2 (p + (2 * (T : ℤ), (T : ℤ))) || knightList.any (fun d => (virtBH T s).1 (p + (2 * (T : ℤ), (T : ℤ)) + d))) =
        ((copyBH T s).2 p || knightList.any (fun d => (copyBH T s).1 (p + d)))
      rw [hany, hHp]

/-- Master exterior transfer theorem: for `k ≥ 8`, `T = 2^k`, `3 * s < T`, `p ∈ D_s`,
    and `0 < p.1 ∨ 0 < p.1 + p.2`, the actual birth at `(2*T + p.1, T + p.2)` at time `T + s`
    equals the copy birth `(copyBH T s).1 p`! -/
lemma actual_eq_copy_exterior {k : ℕ} (hk : 8 ≤ k) {s : ℕ} (hs : 3 * s < 2 ^ k)
    {p : Cell} (hD : inD s p) (hext : 0 < p.1 ∨ 0 < p.1 + p.2) :
    (baseBH (2 ^ k + s)).1 (p + (2 * ((2 ^ k : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ))) = (copyBH (2 ^ k) s).1 p := by
  have hdep : depth (2 ^ k) (p + (2 * ((2 ^ k : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ))) ≤ 8 := by
    unfold depth; simp only [Prod.fst_add, Prod.snd_add]
    rcases hext with hx | hxy
    · have h1 := le_abs_self (p.1 + 2 * ((2 ^ k : ℕ) : ℤ))
      have : 2 * ((2 ^ k : ℕ) : ℤ) - |p.1 + 2 * ((2 ^ k : ℕ) : ℤ)| ≤ 8 := by omega
      exact le_trans (min_le_left _ _) this
    · have h1 := le_abs_self (p.1 + 2 * ((2 ^ k : ℕ) : ℤ))
      have h2 := le_abs_self (p.2 + ((2 ^ k : ℕ) : ℤ))
      have : 3 * ((2 ^ k : ℕ) : ℤ) - |p.1 + 2 * ((2 ^ k : ℕ) : ℤ)| - |p.2 + ((2 ^ k : ℕ) : ℤ)| ≤ 8 := by omega
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) this)
  rw [(actual_eq_virt_exterior hk s _ hdep).1, (virt_eq_copy (2 ^ k) s hs p hD).1]

end BentExterior


namespace BentDiag

open BentCore BentCorner BentBox BentPart3 BentStrip BentStripBits BentTurned BentExterior

/-! ### Part 1: Old Wall on the Diagonal Strip (`15 ≤ s ≤ j`) and `strip_copy_wall_bridge` -/

lemma copyH0_wall_lines {k s : ℕ} (hk : 8 ≤ k) (hs1 : 15 ≤ s) (hs2 : 3 * s < 2 ^ k)
    {x y : ℤ} (hd1 : 0 ≤ 3 * (s : ℤ) + x - y) (hd2 : 3 * (s : ℤ) + x - y ≤ 14)
    (hsum : x + y = 0 ∨ x + y = -2 ∨ x + y = -4) :
    (copyBH (2 ^ k) 0).2 (x, y) = true := by
  set T : ℕ := 2 ^ k
  have hT256 : 256 ≤ T := by
    unfold T; exact le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) hk)
  have hT1 : T = (T - 1) + 1 := by omega
  simp only [copyBH, evolve]
  have hstep : (baseBH T).2 = stepH (baseBH (T - 1)).1 (baseBH (T - 1)).2 := by
    change (evolve originB originB T).2 = _
    rw [hT1]; rfl
  rw [hstep]
  unfold stepH
  rw [Bool.or_eq_true]; right
  rw [List.any_eq_true]
  -- Pick knight move d so that (2T+x+d.1)+(T+y+d.2) = 3*(T-1) = 3T - 3:
  have hpick : ∃ d ∈ knightList, d.1 + d.2 = -(x + y) - 3 := by
    rcases hsum with h0 | hm2 | hm4
    · exact ⟨(-1, -2), by decide, by omega⟩
    · exact ⟨(1, -2), by decide, by omega⟩
    · exact ⟨(-1, 2), by decide, by omega⟩
  rcases hpick with ⟨d, hd, hds⟩
  refine ⟨d, hd, ?_⟩
  have hd_bnd := knight_delta hd
  have hdx := abs_le.mp hd_bnd.1
  have h2x_hi : 2 * x ≤ 14 - 3 * (s : ℤ) := by rcases hsum with h | h | h <;> omega
  have h2x_lo : -4 - 3 * (s : ℤ) ≤ 2 * x := by rcases hsum with h | h | h <;> omega
  have hidx_lo : ((T - 1 : ℕ) : ℤ) ≤ (x, y).1 + 2 * (T : ℤ) + d.1 := by dsimp only; omega
  have hidx_hi : (x, y).1 + 2 * (T : ℤ) + d.1 ≤ 2 * ((T - 1 : ℕ) : ℤ) := by dsimp only; omega
  set r : ℕ := (2 * ((T - 1 : ℕ) : ℤ) - ((x, y).1 + 2 * (T : ℤ) + d.1)).toNat
  have hr_le : r ≤ T - 1 := by unfold r; dsimp only; omega
  have hdiag := baseB_exposed_diag (k := k) (by omega) r hr_le
  have hpt : (2 * ((2 ^ k - 1 : ℕ) : ℤ) - (r : ℤ), ((2 ^ k - 1 : ℕ) : ℤ) + (r : ℤ)) =
      (x, y) + (2 * (T : ℤ), (T : ℤ)) + d := by
    apply Prod.ext <;> (simp only [Prod.fst_add, Prod.snd_add]; unfold r T; dsimp only; omega)
  rwa [hpt] at hdiag

lemma copyH0_no_wall_m1_pos {k : ℕ} (hk : 1 ≤ k) {x y : ℤ} (hsum : x + y = -1 ∨ 1 ≤ x + y) :
    (copyBH (2 ^ k) 0).2 (x, y) = false := by
  simp only [copyBH, evolve]
  rcases hsum with hm1 | hpos
  · have hTeven : (2 ^ k) % 2 = 0 := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ]; omega
    apply baseH_no_subdiag hTeven
    simp only [Prod.fst_add, Prod.snd_add]; omega
  · cases hv : (baseBH (2 ^ k)).2 ((x, y) + (2 * ((2 ^ k : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ))) with
    | false => rfl
    | true =>
      exfalso
      have hbd := (baseH_inD (2 ^ k) _ hv).2.2
      have h1 := le_abs_self ((x, y) + (2 * ((2 ^ k : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ))).1
      have h2 := le_abs_self ((x, y) + (2 * ((2 ^ k : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ))).2
      simp only [Prod.fst_add, Prod.snd_add] at hbd h1 h2
      omega

def copyStripB (T s : ℕ) (p : ℤ × ℕ) : Bool :=
  decide (p.2 ≤ 14) && stripAllowed true p.1 &&
    decide ((p.1 + (p.2 : ℤ) - 3 * (s : ℤ)) % 2 = 0) &&
    (copyBH T s).1 ((p.1 + (p.2 : ℤ) - 3 * (s : ℤ)) / 2, (p.1 - (p.2 : ℤ) + 3 * (s : ℤ)) / 2)

def copyStripH (T s : ℕ) (p : ℤ × ℕ) : Bool :=
  decide (p.2 ≤ 14) && stripAllowed true p.1 &&
    decide ((p.1 + (p.2 : ℤ) - 3 * (s : ℤ)) % 2 = 0) &&
    (copyBH T s).2 ((p.1 + (p.2 : ℤ) - 3 * (s : ℤ)) / 2, (p.1 - (p.2 : ℤ) + 3 * (s : ℤ)) / 2)

lemma strip_copy_wall_bridge {k : ℕ} (hk : 8 ≤ k) :
    ∀ r : ℕ, 3 * (16 + r) < 2 ^ k → ∀ p : ℤ × ℕ,
      (stripEvolve 3 true (copyStripB (2 ^ k) 16) (copyStripH (2 ^ k) 16) r).1 p = copyStripB (2 ^ k) (16 + r) p ∧
      (stripEvolve 3 true (copyStripB (2 ^ k) 16) (copyStripH (2 ^ k) 16) r).2 p = copyStripH (2 ^ k) (16 + r) p := by
  set T : ℕ := 2 ^ k
  intro r hr
  induction r with
  | zero => intro p; exact ⟨rfl, rfl⟩
  | succ r ih =>
    have ih' := ih (by omega)
    have ihB : (stripEvolve 3 true (copyStripB T 16) (copyStripH T 16) r).1 = copyStripB T (16 + r) :=
      funext (fun p => (ih' p).1)
    have ihH : (stripEvolve 3 true (copyStripB T 16) (copyStripH T 16) r).2 = copyStripH T (16 + r) :=
      funext (fun p => (ih' p).2)
    set s : ℕ := 16 + r
    have hs16 : 16 ≤ s := by unfold s; omega
    have hs3 : 3 * s < T := by unfold s; omega
    have hsucc : 16 + (r + 1) = s + 1 := by unfold s; omega
    rw [hsucc]
    intro ⟨h, d⟩
    by_cases hvalid : d ≤ 14 ∧ stripAllowed true h = true
    · obtain ⟨hd14, hall⟩ := hvalid
      have hh_allow : h = -1 ∨ 1 ≤ h := by
        unfold stripAllowed at hall; simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hall; exact hall
      by_cases hpar : (h + (d : ℤ) - 3 * ((s + 1 : ℕ) : ℤ)) % 2 = 0
      · set cell : Cell :=
          ((h + (d : ℤ) - 3 * ((s + 1 : ℕ) : ℤ)) / 2, (h - (d : ℤ) + 3 * ((s + 1 : ℕ) : ℤ)) / 2)
        have hcell_sum : cell.1 + cell.2 = h := by unfold cell; dsimp only; omega
        have hnbr : ∀ (km : Cell) (dh : ℤ) (dd : ℕ),
            km ∈ knightList → dh = -(km.1 + km.2) → (dd : ℤ) = 3 - km.1 + km.2 →
            (copyBH T s).1 (cell + km) = (decide (dd ≤ d) && copyStripB T s (h - dh, d - dd)) := by
          intro km dh dd hkm hdh hdd
          unfold copyStripB
          have hkm_sum : km.1 + km.2 = 3 ∨ km.1 + km.2 = 1 ∨ km.1 + km.2 = -1 ∨ km.1 + km.2 = -3 := by
            simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hkm
            rcases hkm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          by_cases hle : dd ≤ d
          · have hd14' : d - dd ≤ 14 := by omega
            have hpar' : (h - dh + ((d - dd : ℕ) : ℤ) - 3 * (s : ℤ)) % 2 = 0 := by
              push_cast at hpar; omega
            have hpt_eq : ((h - dh + ((d - dd : ℕ) : ℤ) - 3 * (s : ℤ)) / 2,
                (h - dh - ((d - dd : ℕ) : ℤ) + 3 * (s : ℤ)) / 2) = cell + km := by
              apply Prod.ext <;> (unfold cell; simp only [Prod.fst_add, Prod.snd_add]; push_cast at hpar ⊢; omega)
            by_cases hall' : stripAllowed true (h - dh) = true
            · simp only [hle, hd14', hall', hpar', decide_true, Bool.true_and, hpt_eq]
            · have hall'f : stripAllowed true (h - dh) = false := by
                cases hv : stripAllowed true (h - dh) <;> simp_all
              simp only [hle, hd14', hall'f, decide_true, Bool.true_and, Bool.and_false, Bool.false_and]
              have hnot_al : ¬ (h - dh = -1 ∨ 1 ≤ h - dh) := by
                unfold stripAllowed at hall'f; simp only [Bool.not_true, Bool.false_or, decide_eq_false_iff_not] at hall'f; exact hall'f
              have hwall_sum : (cell + km).1 + (cell + km).2 = 0 ∨ (cell + km).1 + (cell + km).2 = -2 ∨
                  (cell + km).1 + (cell + km).2 = -4 := by
                simp only [Prod.fst_add, Prod.snd_add]
                rcases hh_allow with rfl | h1 <;> rcases hkm_sum with hm | hm | hm | hm <;> omega
              have hH0 : (copyBH T 0).2 (cell + km) = true := by
                apply copyH0_wall_lines hk (by omega) hs3 _ _ hwall_sum
                · unfold cell; simp only [Prod.fst_add, Prod.snd_add]; push_cast at hpar ⊢; omega
                · unfold cell; simp only [Prod.fst_add, Prod.snd_add]; push_cast at hpar ⊢; omega
              exact evolve_B_false_of_H _ _ (t := 0) (u := s) (by omega) (cell + km) hH0
          · simp only [hle, decide_false, Bool.false_and]
            cases hv : (copyBH T s).1 (cell + km) with
            | false => rfl
            | true =>
              exfalso
              have hbd := (copyB_inD T s _ hv).2.2
              have h1 := neg_le_abs (cell + km).1
              have h2 := le_abs_self (cell + km).2
              unfold cell at hbd h1 h2; simp only [Prod.fst_add, Prod.snd_add] at hbd h1 h2
              push_cast at hpar; omega
        have hprev : (copyBH T s).2 cell = (decide (3 ≤ d) && copyStripH T s (h, d - 3)) := by
          unfold copyStripH
          by_cases h3 : 3 ≤ d
          · have hd14' : d - 3 ≤ 14 := by omega
            have hpar' : (h + ((d - 3 : ℕ) : ℤ) - 3 * (s : ℤ)) % 2 = 0 := by
              push_cast at hpar; omega
            have hpt_eq : ((h + ((d - 3 : ℕ) : ℤ) - 3 * (s : ℤ)) / 2,
                (h - ((d - 3 : ℕ) : ℤ) + 3 * (s : ℤ)) / 2) = cell := by
              apply Prod.ext <;> (unfold cell; dsimp only; push_cast at hpar ⊢; omega)
            simp only [h3, hd14', hall, hpar', decide_true, Bool.true_and, hpt_eq]
          · simp only [h3, decide_false, Bool.false_and]
            cases hv : (copyBH T s).2 cell with
            | false => rfl
            | true =>
              exfalso
              have hnot0 : (copyBH T 0).2 cell = false := copyH0_no_wall_m1_pos (by omega) (by rwa [hcell_sum])
              have hbd := (copyH_inD_of_not_old hnot0 hv).2.2
              have h1 := neg_le_abs cell.1; have h2 := le_abs_self cell.2
              unfold cell at hbd h1 h2; dsimp only at hbd h1 h2; push_cast at hpar; omega
        set f : Cell → Bool := fun km => (copyBH T s).1 (cell + km)
        set g : ℤ × ℕ → Bool := fun m => decide (m.2 ≤ d) && copyStripB T s (h - m.1, d - m.2)
        have hcnt : stripHitCount 3 (copyStripB T s) h d = hitCount (copyBH T s).1 cell := by
          unfold stripHitCount hitCount
          rw [← (knightListC3_perm.filter f).length_eq]
          unfold stripMoves knightListC3; simp only [show ¬(3 = 2) by decide, ↓reduceIte]
          symm
          exact filter_cons_length_eq f g (hnbr (1, -2) 1 0 (by decide) rfl rfl) <|
            filter_cons_length_eq f g (hnbr (2, -1) (-1) 0 (by decide) rfl rfl) <|
            filter_cons_length_eq f g (hnbr (-1, -2) 3 2 (by decide) rfl rfl) <|
            filter_cons_length_eq f g (hnbr (2, 1) (-3) 2 (by decide) rfl rfl) <|
            filter_cons_length_eq f g (hnbr (-2, -1) 3 4 (by decide) rfl rfl) <|
            filter_cons_length_eq f g (hnbr (1, 2) (-3) 4 (by decide) rfl rfl) <|
            filter_cons_length_eq f g (hnbr (-2, 1) 1 6 (by decide) rfl rfl) <|
            filter_cons_length_eq f g (hnbr (-1, 2) (-1) 6 (by decide) rfl rfl) rfl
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
          exact any_cons_eq f g (hnbr (1, -2) 1 0 (by decide) rfl rfl) <|
            any_cons_eq f g (hnbr (2, -1) (-1) 0 (by decide) rfl rfl) <|
            any_cons_eq f g (hnbr (-1, -2) 3 2 (by decide) rfl rfl) <|
            any_cons_eq f g (hnbr (2, 1) (-3) 2 (by decide) rfl rfl) <|
            any_cons_eq f g (hnbr (-2, -1) 3 4 (by decide) rfl rfl) <|
            any_cons_eq f g (hnbr (1, 2) (-3) 4 (by decide) rfl rfl) <|
            any_cons_eq f g (hnbr (-2, 1) 1 6 (by decide) rfl rfl) <|
            any_cons_eq f g (hnbr (-1, 2) (-1) 6 (by decide) rfl rfl) rfl
        dsimp only [f, g] at hany
        constructor
        · simp only [stripEvolve, stripStepB, ihB, ihH, hd14, hall, decide_true, Bool.true_and, ← hprev, hcnt]
          unfold copyStripB; simp only [hd14, hall, hpar, decide_true, Bool.true_and]; rfl
        · simp only [stripEvolve, stripStepH, ihB, ihH, hd14, hall, decide_true, Bool.true_and, ← hprev, hany]
          unfold copyStripH; simp only [hd14, hall, hpar, decide_true, Bool.true_and]; rfl
      · -- Parity mismatch
        have hnoB : ∀ m ∈ stripMoves 3, (decide (m.2 ≤ d) && copyStripB T s (h - m.1, d - m.2)) = false := by
          intro m hm
          by_cases hmd : m.2 ≤ d
          · simp only [hmd, decide_true, Bool.true_and]
            unfold copyStripB
            have hm_odd : (m.1 + (m.2 : ℤ)) % 2 ≠ 0 := by
              simp only [stripMoves, show ¬(3 = 2) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have hpar' : ¬ ((h - m.1 + ((d - m.2 : ℕ) : ℤ) - 3 * (s : ℤ)) % 2 = 0) := by
              push_cast at hpar; omega
            simp [hpar']
          · simp [hmd]
        have hcnt0 : stripHitCount 3 (copyStripB T s) h d = 0 := by
          unfold stripHitCount
          have : (stripMoves 3).filter (fun m => decide (m.2 ≤ d) && copyStripB T s (h - m.1, d - m.2)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro m hm ht; rw [hnoB m hm] at ht; exact Bool.noConfusion ht
          rw [this]; rfl
        have hany0 : (stripMoves 3).any (fun m => decide (m.2 ≤ d) && copyStripB T s (h - m.1, d - m.2)) = false := by
          rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
          rcases hA with ⟨m, hm, ht⟩; rw [hnoB m hm] at ht; exact Bool.noConfusion ht
        have hprev0 : (decide (3 ≤ d) && copyStripH T s (h, d - 3)) = false := by
          by_cases h3 : 3 ≤ d
          · simp only [h3, decide_true, Bool.true_and]
            unfold copyStripH
            have hpar' : ¬ ((h + ((d - 3 : ℕ) : ℤ) - 3 * (s : ℤ)) % 2 = 0) := by
              push_cast at hpar; omega
            simp [hpar']
          · simp [h3]
        constructor
        · simp only [stripEvolve, stripStepB, ihB, ihH, hcnt0, show decide (0 = 1) = false from rfl, Bool.and_false]
          unfold copyStripB; simp only [hpar, decide_false, Bool.and_false, Bool.false_and]
        · simp only [stripEvolve, stripStepH, ihB, ihH, hany0, hprev0, Bool.or_false, Bool.and_false]
          unfold copyStripH; simp only [hpar, decide_false, Bool.and_false, Bool.false_and]
    · have hf : (decide (d ≤ 14) && stripAllowed true h) = false := by
        by_cases hd14 : d ≤ 14 <;> by_cases hall : stripAllowed true h = true <;> simp_all
      constructor
      · simp only [stripEvolve, stripStepB, hf, Bool.false_and]
        unfold copyStripB; simp [hf]
      · simp only [stripEvolve, stripStepH, hf, Bool.false_and]
        unfold copyStripH; simp [hf]

/-! ### Part 2: Finite Check at `s = 16` (`checkCopyDiag16`) + Wall Block-16 Propagation -/

def checkCopyDiag16 : Bool :=
  let c16 := iterBox 16 copyBox0
  let orig3H := (originStripBits 3).2
  -- Check all ix, iy in [84..148] (x, y in [-32..32]):
  --   h = x + y = ix + iy - 232
  --   d = 48 + x - y = 48 + ix - iy  (0 ≤ d ≤ 14 <-> iy ≤ ix + 48 ∧ ix + 48 ≤ iy + 14)
  --   allowed: h = -1 or h ≥ 1 <-> ix + iy = 231 ∨ 233 ≤ ix + iy
  (List.range 65).all fun rx =>
    let ix := 84 + rx
    (List.range 65).all fun ry =>
      let iy := 84 + ry
      if ix + 48 < iy || iy + 14 < ix + 48 then true else
      if !(ix + iy == 231 || 233 ≤ ix + iy) then true else
      let idx := iy * boxPitch + ix
      let d := ix + 48 - iy
      let bOk := c16.1.testBit idx == (ix == 100 && iy == 148)
      let hOk :=
        if 234 ≤ ix + iy && ix + iy ≤ 262 then
          c16.2.testBit idx == orig3H.testBit (d * 208 + (ix + iy - 152))
        else true
      bOk && hOk

set_option maxHeartbeats 2000000 in
lemma copyDiag16_verified : checkCopyDiag16 = true := by decide +kernel

/-- Reflection symmetry of `pascalActive m`: `pascalActive m (-k) = pascalActive m k`,
    hence `pascalSig m 0 = 0` for all `m ≥ 1`! -/
lemma pascalActive_neg (m : ℕ) : ∀ k : ℤ, pascalActive m (-k) = pascalActive m k := by
  induction m with
  | zero =>
    intro k; unfold pascalActive pascalSig
    by_cases hk : k = 0
    · subst hk; rfl
    · have : -k ≠ 0 := by omega
      simp [hk, this]
  | succ m ih =>
    intro k
    rw [pascalActive_succ, pascalActive_succ]
    have e1 : -k - 1 = -(k + 1) := by ring
    have e2 : -k + 1 = -(k - 1) := by ring
    rw [e1, e2, ih (k + 1), ih (k - 1), Bool.xor_comm]

lemma pascalSig_zero_eq_zero {m : ℕ} (hm : 1 ≤ m) : pascalSig m 0 = 0 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hact : pascalActive (m' + 1) 0 = false := by
    rw [pascalActive_succ]
    have e1 : (0 : ℤ) - 1 = -1 := by ring
    have e2 : (0 : ℤ) + 1 = 1 := by ring
    rw [e1, e2, pascalActive_neg m' 1, Bool.xor_self]
  unfold pascalActive at hact
  exact not_not.mp (of_decide_eq_false hact)

def wallSig (m : ℕ) (k : ℤ) : ℕ := if 0 < k then pascalSig m k else 0

lemma wallSig_next {m : ℕ} (hm : 1 ≤ m) (k : ℤ) (hk : 0 < k) :
    nextSig (wallSig m) k = pascalSig (m + 1) k := by
  rw [pascalSig_succ]
  unfold nextSig wallSig
  have hkp : 0 < k + 1 := by omega
  by_cases hk1 : k = 1
  · subst hk1
    have h0 : pascalSig m 0 = 0 := pascalSig_zero_eq_zero hm
    simp [h0]
  · have hkm : 0 < k - 1 := by omega
    simp only [hkm, hkp, ↓reduceIte]

def WallSigMatches (m : ℕ) (B H : ℤ × ℕ → Bool) : Prop :=
  (∀ h d, B (h, d) = true ↔ d = 0 ∧ ∃ k : ℤ, 0 < k ∧ h = 16 * k ∧ pascalSig m k ≠ 0) ∧
  (∀ k : ℤ, 0 < k → pascalSig m k ≠ 0 → ∀ u d, -14 ≤ u → u ≤ 14 → d ≤ 14 →
    H (16 * k + u, d) = patchH 3 (decide (pascalSig m k = 2)) u d)

/-- Unpack `wallTwo_verified`: a single seed at `h = 16` with `wall = true` yields zero births on `[-1..16] × [0..14]`! -/
lemma strip_wall_one_seed_16 (isPos : Bool) :
    let B0 : ℤ × ℕ → Bool := fun p => decide (p = (16, 0))
    let H0 : ℤ × ℕ → Bool := fun p => decide (stripAllowed true p.1 = true) && patchH 3 isPos (p.1 - 16) p.2
    ∀ h : ℤ, -1 ≤ h → h ≤ 16 → ∀ d ≤ 14,
      (stripEvolve 3 true B0 H0 16).1 (h, d) = false := by
  intro B0 H0 h hh1 hh2 d hd
  have hw := wallTwo_verified
  unfold checkWallTwo at hw
  have h1 := List.all_eq_true.mp hw isPos (by cases isPos <;> decide)
  have h2 := List.all_eq_true.mp h1 d (List.mem_range.mpr (by omega))
  rw [beq_iff_eq] at h2
  clear hw h1
  set st0 := buildSeedBitsNat (originStripBits 3).2 true 80 200 [(96, isPos)]
  have hm0 : StripBitMatches true 80 200 B0 H0 st0 := by
    apply buildSeedBitsNat_matches 3 true (by decide) (by decide) (by decide) [(96, isPos)]
    · intro pr hpr; simp at hpr; subst hpr; dsimp only; omega
    · intro p1 hp1 p2 hp2 hne; simp at hp1 hp2; subst hp1; subst hp2; exact (hne rfl).elim
    · intro ix d' _ _ _; unfold B0
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      by_cases h0 : d' = 0 ∧ ix = 96
      · rcases h0 with ⟨rfl, rfl⟩; simp
      · have a1 : ¬ (((ix : ℤ) - ((80 : ℕ) : ℤ), d') = (16, 0)) := by
          intro heq; rcases Prod.mk.inj heq with ⟨hx, hy⟩; exact h0 ⟨hy, by omega⟩
        have a2 : (decide (d' = 0) && decide (96 = ix)) = false := by
          by_cases hd0 : d' = 0 <;> by_cases hix96 : 96 = ix <;> simp_all
        rw [decide_eq_false a1, a2]
    · intro ix d' _ _ hall; unfold H0
      simp only [hall, decide_true, Bool.true_and, List.any_cons, List.any_nil, Bool.or_false]
      have heq : (ix : ℤ) - ((80 : ℕ) : ℤ) - 16 = (ix : ℤ) - ((96 : ℕ) : ℤ) := by omega
      rw [heq]
    · intro ix d' _ _ hall; unfold B0
      have hne : (ix : ℤ) - ((80 : ℕ) : ℤ) ≠ 16 := by
        intro heq; unfold stripAllowed at hall; rw [heq] at hall; exact Bool.noConfusion hall
      have hne2 : ((ix : ℤ) - ((80 : ℕ) : ℤ), d') ≠ (16, 0) := by intro h'; exact hne (Prod.mk.inj h').1
      rw [decide_eq_false hne2]
    · intro ix d' _ _ hall; unfold H0; rw [hall]; rfl
  have hm16 : StripBitMatches true 80 200
      (stripEvolve 3 true B0 H0 16).1 (stripEvolve 3 true B0 H0 16).2
      (iterStripBits 3 true 80 200 16 st0) := by
    have hstep : ∀ (st : ℕ × ℕ), StripBitMatches true 80 200 B0 H0 st →
        ∀ s ≤ 16, StripBitMatches true 80 200
          (stripEvolve 3 true B0 H0 s).1 (stripEvolve 3 true B0 H0 s).2
          (iterStripBits 3 true 80 200 s st) := by
      intro st hst s hs
      induction s with
      | zero => dsimp only [stripEvolve, iterStripBits]; exact hst
      | succ s ih =>
        have hiter : iterStripBits 3 true 80 200 (s + 1) st =
            stepStripBits 3 true 80 200 (iterStripBits 3 true 80 200 s st) := by
          have := iterStripBits_add 3 true 80 200 s 1 st; simpa [iterStripBits] using this
        rw [hiter]
        apply stepStripBits_sound (Or.inr rfl) true (by decide) (by decide) (by decide) (ih (by omega))
        intro h' d' hb'
        obtain ⟨u, hu, _, h2'⟩ := strip_B_reach (Or.inr rfl) true B0 H0 (fun x => x = 16)
          (fun h1 d1 hb1 => by unfold B0 at hb1; rw [decide_eq_true_eq] at hb1; rcases Prod.mk.inj hb1 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
          s h' d' hb'
        subst hu; rw [abs_le] at h2'; omega
    exact hstep st0 hm0 16 le_rfl
  set off : ℕ := (h + 1).toNat
  have hoff18 : off < 18 := by unfold off; omega
  have hbit := congrArg (fun n => n.testBit off) h2
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_pow2_sub_one, decide_eq_true hoff18, Bool.and_true, Nat.zero_testBit] at hbit
  set ix : ℕ := 79 + off
  have hix_le : ix ≤ 200 := by unfold ix; omega
  have hidx : d * 208 + 79 + off = d * 208 + ix := by unfold ix; omega
  rw [hidx, (hm16.2 ix d hix_le hd).1] at hbit
  have hh_eq : (ix : ℤ) - ((80 : ℕ) : ℤ) = h := by unfold ix off; omega
  rwa [hh_eq] at hbit

/-- Left-side locality for `wall = true` on `h ≤ 46 - s - d`: seeds at `h ≥ 48` cannot affect `h ≤ 16` at `s = 16`! -/
lemma strip_wall_left_local (B0 H0 B0' H0' : ℤ × ℕ → Bool)
    (hB0' : ∀ (h : ℤ) (d : ℕ), B0' (h, d) = true → d = 0 ∧ h = 16)
    (hBeq : ∀ (h : ℤ) (d : ℕ), d ≤ 14 → h ≤ 46 - (d : ℤ) → B0 (h, d) = B0' (h, d))
    (hHeq : ∀ (h : ℤ) (d : ℕ), d ≤ 14 → h ≤ 33 → H0 (h, d) = H0' (h, d)) :
    ∀ (s : ℕ), s ≤ 16 → ∀ (h : ℤ) (d : ℕ), d ≤ 14 → h ≤ 46 - (s : ℤ) - (d : ℤ) →
      (stripEvolve 3 true B0 H0 s).1 (h, d) = (stripEvolve 3 true B0' H0' s).1 (h, d) ∧
      ((d < 3 * s ∨ h ≤ 33) →
        (stripEvolve 3 true B0 H0 s).2 (h, d) = (stripEvolve 3 true B0' H0' s).2 (h, d)) := by
  intro s hs
  induction s with
  | zero =>
    intro h d hd hle
    simp only [Nat.cast_zero, sub_zero] at hle
    refine ⟨hBeq h d hd hle, fun hcond => ?_⟩
    rcases hcond with hlt | h33
    · simp at hlt
    · exact hHeq h d hd h33
  | succ s ih =>
    intro h d hd hle
    have ihs := ih (by omega)
    have hBprev : ∀ m ∈ stripMoves 3, m.2 ≤ d →
        (stripEvolve 3 true B0 H0 s).1 (h - m.1, d - m.2) =
        (stripEvolve 3 true B0' H0' s).1 (h - m.1, d - m.2) := by
      intro m hm hmd
      obtain ⟨mb1, _, _⟩ := stripMoves_bounds (Or.inr rfl) hm
      have hm1 := abs_le.mp mb1
      have hdcast : ((d - m.2 : ℕ) : ℤ) = (d : ℤ) - (m.2 : ℤ) := Nat.cast_sub hmd
      exact (ihs (h - m.1) (d - m.2) (by omega) (by rw [hdcast]; push_cast at hle; omega)).1
    have hcnt : stripHitCount 3 (stripEvolve 3 true B0 H0 s).1 h d =
        stripHitCount 3 (stripEvolve 3 true B0' H0' s).1 h d := by
      unfold stripHitCount; congr 1; apply List.filter_congr
      intro m hm; by_cases hmd : m.2 ≤ d
      · simp only [hmd, decide_true, Bool.true_and]; exact hBprev m hm hmd
      · simp [hmd]
    have hany : (stripMoves 3).any (fun m => decide (m.2 ≤ d) && (stripEvolve 3 true B0 H0 s).1 (h - m.1, d - m.2)) =
        (stripMoves 3).any (fun m => decide (m.2 ≤ d) && (stripEvolve 3 true B0' H0' s).1 (h - m.1, d - m.2)) := by
      apply list_any_eq_of_mem
      intro m hm; by_cases hmd : m.2 ≤ d
      · simp only [hmd, decide_true, Bool.true_and]; exact hBprev m hm hmd
      · simp [hmd]
    constructor
    · simp only [stripEvolve, stripStepB, hd, decide_true, Bool.true_and, hcnt]
      by_cases hhit : stripHitCount 3 (stripEvolve 3 true B0' H0' s).1 h d = 1
      · by_cases h3 : 3 ≤ d
        · have hpos : 0 < ((stripMoves 3).filter
              (fun m => decide (m.2 ≤ d) && (stripEvolve 3 true B0' H0' s).1 (h - m.1, d - m.2))).length := by
            unfold stripHitCount at hhit; omega
          obtain ⟨m, hm⟩ := List.exists_mem_of_length_pos hpos
          rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hm
          obtain ⟨u, hu, _, hu2⟩ := strip_B_reach (Or.inr rfl) true B0' H0' (fun x => x = 16) hB0' s _ _ hm.2.2
          subst hu
          obtain ⟨_, mb2, _⟩ := stripMoves_bounds (Or.inr rfl) hm.1
          have htri : |h - 16| ≤ |(h - m.1) - 16| + |m.1| := by
            have : h - 16 = ((h - m.1) - 16) + m.1 := by ring
            rw [this]; exact abs_add_le _ _
          have hdist : |h - 16| ≤ 3 * ((s + 1 : ℕ) : ℤ) := by
            push_cast at hu2 mb2 ⊢; linarith
          have hdcast : ((d - 3 : ℕ) : ℤ) = (d : ℤ) - 3 := Nat.cast_sub h3
          have hHprev : (stripEvolve 3 true B0 H0 s).2 (h, d - 3) =
              (stripEvolve 3 true B0' H0' s).2 (h, d - 3) := by
            apply (ihs h (d - 3) (by omega) (by rw [hdcast]; push_cast at hle; omega)).2
            by_cases hlt : d - 3 < 3 * s
            · exact Or.inl hlt
            · right; have hle14 : 3 * ((s + 1 : ℕ) : ℤ) ≤ 14 := by push_cast; omega
              have hbd := abs_le.mp (le_trans hdist hle14); omega
          rw [hHprev]
        · simp [h3]
      · simp [hhit]
    · intro hcond
      simp only [stripEvolve, stripStepH, hd, decide_true, Bool.true_and, hany]
      by_cases h3 : 3 ≤ d
      · have hdcast : ((d - 3 : ℕ) : ℤ) = (d : ℤ) - 3 := Nat.cast_sub h3
        have hHprev : (stripEvolve 3 true B0 H0 s).2 (h, d - 3) =
            (stripEvolve 3 true B0' H0' s).2 (h, d - 3) := by
          apply (ihs h (d - 3) (by omega) (by rw [hdcast]; push_cast at hle; omega)).2
          rcases hcond with hlt | h33
          · left; omega
          · exact Or.inr h33
        rw [hHprev]
      · simp [h3]

/-- Wall block-16 propagation step! -/
lemma wall_block_step {m : ℕ} (hm1 : 1 ≤ m) {B H : ℤ × ℕ → Bool} (hm : WallSigMatches m B H) :
    WallSigMatches (m + 1) (stripEvolve 3 true B H 16).1 (stripEvolve 3 true B H 16).2 := by
  obtain ⟨hB, hH⟩ := hm
  -- Erase marks outside radius 14 of positive active seeds (all sit on `h ≥ 2`!)
  set H' : ℤ × ℕ → Bool := fun p =>
    let q := (p.1 + 16 - 16 * ((m : ℤ) % 2)) / 32
    let k0 := 2 * q + (m : ℤ) % 2
    if decide (0 < k0) && decide (pascalSig m k0 ≠ 0) &&
       decide (-14 ≤ p.1 - 16 * k0) && decide (p.1 - 16 * k0 ≤ 14) then
      patchH 3 (decide (pascalSig m k0 = 2)) (p.1 - 16 * k0) p.2
    else false
  have hH'_zero : ∀ h d, h ≤ 0 → H' (h, d) = false := by
    intro h d hh; unfold H'; dsimp only
    split_ifs with hc
    · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
    · rfl
  have hH_near : ∀ h d, d ≤ 14 → (∃ u, (∃ k : ℤ, 0 < k ∧ u = 16 * k ∧ pascalSig m k ≠ 0) ∧ |h - u| ≤ 14) →
      H (h, d) = H' (h, d) := by
    intro h d hd ⟨u, ⟨k, hkpos, hu, hne⟩, hdist⟩
    subst hu
    have hdist' := abs_le.mp hdist
    have hpar := (pascalSig_supp m k hne).2.2
    have hk0 : 2 * ((h + 16 - 16 * ((m : ℤ) % 2)) / 32) + (m : ℤ) % 2 = k := by omega
    unfold H'; dsimp only; rw [hk0]
    have ha : -14 ≤ h - 16 * k := by omega
    have hb : h - 16 * k ≤ 14 := by omega
    simp only [hkpos, hne, ha, hb, ne_eq, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
    have heq : 16 * k + (h - 16 * k) = h := by ring
    have := hH k hkpos hne (h - 16 * k) d ha hb hd
    rwa [heq] at this
  have herase := strip_erase_marks_16 (Or.inr rfl) true B H H'
    (fun u => ∃ k : ℤ, 0 < k ∧ u = 16 * k ∧ pascalSig m k ≠ 0)
    (fun h d hb => (hB h d).mp hb) hH_near
  -- Notice `(B, H')` satisfies `SigMatches 3 m (wallSig m) B H'`!
  have hsig_wall : SigMatches 3 m (wallSig m) B H' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k; unfold wallSig; split_ifs
      · cases m with | zero => omega | succ m' =>
          cases m' with
          | zero => unfold pascalSig; split_ifs <;> omega
          | succ m'' => rw [pascalSig_succ]; unfold nextSig; split_ifs <;> omega
      · exact Nat.zero_le 2
    · intro k hk; unfold wallSig at hk; split_ifs at hk with hkpos
      · exact (pascalSig_supp m k hk).2.2
      · omega
    · intro h d; rw [hB h d]; constructor
      · rintro ⟨rfl, k, hkpos, rfl, hne⟩; exact ⟨rfl, k, rfl, by unfold wallSig; simp [hkpos, hne]⟩
      · rintro ⟨rfl, k, rfl, hne⟩; unfold wallSig at hne; split_ifs at hne with hkpos
        · exact ⟨rfl, k, hkpos, rfl, hne⟩
        · omega
    · intro k hk u d hu1 hu2 hd
      unfold wallSig at hk; split_ifs at hk with hkpos
      · have heq : 16 * k + u = 16 * k + u := rfl
        rw [← hH_near (16 * k + u) d hd ⟨16 * k, ⟨k, hkpos, rfl, hk⟩, by rw [abs_le]; omega⟩,
            hH k hkpos hk u d hu1 hu2 hd]
        unfold wallSig; simp [hkpos]
      · omega
  have hfree := strip_block_step (Or.inr rfl) hsig_wall
  have hB16_ge : ∀ h d, B (h, d) = true → d = 0 ∧ 16 ≤ h := by
    intro h d hb; obtain ⟨rfl, k, hkpos, rfl, _⟩ := (hB h d).mp hb; exact ⟨rfl, by omega⟩
  have hwnr := strip_wall_no_return B H' H' hB16_ge (fun _ _ _ _ => rfl) (fun h d hh => ⟨hH'_zero h d hh, hH'_zero h d hh⟩) 16 le_rfl
  -- Split on parity of `m`: when `m` is even, all seeds have `h ≥ 32`, so wall=true = wall=false EVERYWHERE!
  by_cases hmeven : m % 2 = 0
  · have hall_eq : ∀ s ≤ 16, ∀ h d, d ≤ 14 →
        (stripEvolve 3 true B H' s).1 (h, d) = (stripEvolve 3 false B H' s).1 (h, d) ∧
        (stripEvolve 3 true B H' s).2 (h, d) = (stripEvolve 3 false B H' s).2 (h, d) := by
      have hB32 : ∀ h d, B (h, d) = true → d = 0 ∧ 32 ≤ h := by
        intro h d hb; obtain ⟨rfl, k, hkpos, rfl, hne⟩ := (hB h d).mp hb
        have hpar := (pascalSig_supp m k hne).2.2
        exact ⟨rfl, by omega⟩
      have hBge2 : ∀ (w : Bool) (s : ℕ), s ≤ 16 → ∀ h d, d ≤ 14 →
          (stripEvolve 3 w B H' s).1 (h, d) = true → 32 - (s : ℤ) - (d : ℤ) ≤ h := by
        intro w s _ h d _ hb
        obtain ⟨u, hu, h1, _⟩ := strip_B_reach (Or.inr rfl) w B H' (fun x => 32 ≤ x) hB32 s h d hb
        have := neg_le_abs (h - u); omega
      intro s hs
      induction s with
      | zero => intro h d _; exact ⟨rfl, rfl⟩
      | succ s ih =>
        intro h d hd
        have ihs := ih (by omega)
        by_cases hh1 : 1 ≤ h
        · have hall : stripAllowed true h = stripAllowed false h := by unfold stripAllowed; simp [hh1]
          have hcnt : stripHitCount 3 (stripEvolve 3 true B H' s).1 h d =
              stripHitCount 3 (stripEvolve 3 false B H' s).1 h d := by
            unfold stripHitCount; congr 1; apply List.filter_congr
            intro mo _; by_cases hmd : mo.2 ≤ d
            · simp only [hmd, decide_true, Bool.true_and]; exact (ihs (h - mo.1) (d - mo.2) (by omega)).1
            · simp [hmd]
          have hany : (stripMoves 3).any (fun mo => decide (mo.2 ≤ d) && (stripEvolve 3 true B H' s).1 (h - mo.1, d - mo.2)) =
              (stripMoves 3).any (fun mo => decide (mo.2 ≤ d) && (stripEvolve 3 false B H' s).1 (h - mo.1, d - mo.2)) := by
            apply list_any_eq_of_mem; intro mo _; by_cases hmd : mo.2 ≤ d
            · simp only [hmd, decide_true, Bool.true_and]; exact (ihs (h - mo.1) (d - mo.2) (by omega)).1
            · simp [hmd]
          constructor
          · simp only [stripEvolve, stripStepB, hall, hcnt]
            by_cases h3 : 3 ≤ d
            · simp only [h3, decide_true, Bool.true_and, (ihs h (d - 3) (by omega)).2]
            · simp [h3]
          · simp only [stripEvolve, stripStepH, hall, hany]
            by_cases h3 : 3 ≤ d
            · simp only [h3, decide_true, Bool.true_and, (ihs h (d - 3) (by omega)).2]
            · simp [h3]
        · -- `h ≤ 0`: in BOTH runs, no birth can hit `(h, d)` and H stays false!
          have hnoB : ∀ (w : Bool) (mo : ℤ × ℕ), mo ∈ stripMoves 3 → mo.2 ≤ d →
              (stripEvolve 3 w B H' s).1 (h - mo.1, d - mo.2) = false := by
            intro w mo hmo hmd
            cases hv : (stripEvolve 3 w B H' s).1 (h - mo.1, d - mo.2) with
            | false => rfl
            | true =>
              exfalso; have hge := hBge2 w s (by omega) _ _ (by omega) hv
              obtain ⟨mb1, _, _⟩ := stripMoves_bounds (Or.inr rfl) hmo
              have hm1 := abs_le.mp mb1
              have hdcast : ((d - mo.2 : ℕ) : ℤ) = (d : ℤ) - (mo.2 : ℤ) := Nat.cast_sub hmd
              rw [hdcast] at hge; omega
          have hcnt0 : ∀ w, stripHitCount 3 (stripEvolve 3 w B H' s).1 h d = 0 := by
            intro w; unfold stripHitCount
            have : (stripMoves 3).filter (fun mo => decide (mo.2 ≤ d) && (stripEvolve 3 w B H' s).1 (h - mo.1, d - mo.2)) = [] := by
              rw [List.filter_eq_nil_iff]; intro mo hmo ht
              simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; rw [hnoB w mo hmo ht.1] at ht; exact Bool.noConfusion ht.2
            rw [this]; rfl
          have hany0 : ∀ w, (stripMoves 3).any (fun mo => decide (mo.2 ≤ d) && (stripEvolve 3 w B H' s).1 (h - mo.1, d - mo.2)) = false := by
            intro w; rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
            rcases hA with ⟨mo, hmo, ht⟩; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
            rw [hnoB w mo hmo ht.1] at ht; exact Bool.noConfusion ht.2
          have hH0_s : ∀ w (u : ℕ), u ≤ s → ∀ d' ≤ 14, (stripEvolve 3 w B H' u).2 (h, d') = false := by
            intro w u hu
            induction u with
            | zero => intro d' _; exact hH'_zero h d' (by omega)
            | succ u ihu =>
              intro d' hd'
              simp only [stripEvolve, stripStepH]
              have hany_u : (stripMoves 3).any (fun mo => decide (mo.2 ≤ d') && (stripEvolve 3 w B H' u).1 (h - mo.1, d' - mo.2)) = false := by
                rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
                rcases hA with ⟨mo, hmo, ht⟩; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
                have hge := hBge2 w u (by omega) _ _ (by omega) ht.2
                obtain ⟨mb1, _, _⟩ := stripMoves_bounds (Or.inr rfl) hmo
                have hm1 := abs_le.mp mb1
                have hdcast : ((d' - mo.2 : ℕ) : ℤ) = (d' : ℤ) - (mo.2 : ℤ) := Nat.cast_sub ht.1
                rw [hdcast] at hge; omega
              rw [hany_u, Bool.or_false]
              by_cases h3 : 3 ≤ d'
              · simp [h3, ihu (by omega) (d' - 3) (by omega)]
              · simp [h3]
          constructor
          · simp only [stripEvolve, stripStepB, hcnt0]; simp
          · simp only [stripEvolve, stripStepH, hany0, Bool.or_false]
            by_cases h3 : 3 ≤ d
            · simp [h3, hH0_s true s le_rfl (d - 3) (by omega), hH0_s false s le_rfl (d - 3) (by omega)]
            · simp [h3]
    constructor
    · intro h d
      by_cases hd14 : d ≤ 14
      · rw [herase.1 (h, d), (hall_eq 16 le_rfl h d hd14).1, hfree.2.2.1 h d]
        constructor
        · rintro ⟨rfl, k, rfl, hne⟩
          have hkpos : 0 < k := by
            by_contra hle
            unfold nextSig wallSig at hne
            have a1 : ¬ (0 < k - 1) := by omega
            by_cases hk0 : k = 0
            · subst hk0
              have : (0 - ((m + 1 : ℕ) : ℤ)) % 2 ≠ 0 := by omega
              have hp := hfree.2.1 0 hne; omega
            · have a2 : ¬ (0 < k + 1) := by omega
              simp only [a1, a2, ↓reduceIte] at hne; exact hne rfl
          rw [wallSig_next hm1 k hkpos] at hne
          exact ⟨rfl, k, hkpos, rfl, hne⟩
        · rintro ⟨rfl, k, hkpos, rfl, hne⟩
          exact ⟨rfl, k, rfl, by rwa [wallSig_next hm1 k hkpos]⟩
      · constructor
        · intro hb; exfalso; simp only [stripEvolve, stripStepB, hd14, decide_false, Bool.false_and] at hb
          exact Bool.noConfusion hb
        · rintro ⟨rfl, _⟩; exact (hd14 (Nat.zero_le 14)).elim
    · intro k hkpos hne u d hu1 hu2 hd
      rw [herase.2 (16 * k + u) d hd, (hall_eq 16 le_rfl (16 * k + u) d hd).2]
      have hne' : nextSig (wallSig m) k ≠ 0 := by rwa [wallSig_next hm1 k hkpos]
      rw [hfree.2.2.2 k hne' u d hu1 hu2 hd, wallSig_next hm1 k hkpos]
  · -- `m` is odd (`m + 1` is even): on `h ≥ 16` use `strip_wall_no_return`, on `h ≤ 16` use `wallTwo_verified`!
    have hmodd : m % 2 = 1 := by omega
    -- First show `(stripEvolve 3 true B H' 16).1 (h, d) = false` for all `h ≤ 16, d ≤ 14`:
    have hleft0 : ∀ h : ℤ, h ≤ 16 → ∀ d ≤ 14, (stripEvolve 3 true B H' 16).1 (h, d) = false := by
      intro h hh d hd
      by_cases hall : stripAllowed true h = false
      · simp only [stripEvolve, stripStepB, hall, Bool.and_false, Bool.false_and]
      · have hh1 : -1 ≤ h := by
          unfold stripAllowed at hall; simp only [Bool.not_true, Bool.false_or, decide_eq_false_iff_not, not_not] at hall
          omega
        by_cases h1 : pascalSig m 1 = 0
        · -- No seed at `k = 1`, so all seeds have `k ≥ 3` (`h ≥ 48`)!
          cases hv : (stripEvolve 3 true B H' 16).1 (h, d) with
          | false => rfl
          | true =>
            exfalso
            obtain ⟨u, hu, hdist, _⟩ := strip_B_reach (Or.inr rfl) true B H' (fun x => 48 ≤ x)
              (fun h' d' hb' => by
                obtain ⟨rfl, k, hkpos, rfl, hne⟩ := (hB h' d').mp hb'
                have hpar := (pascalSig_supp m k hne).2.2
                have hk3 : 3 ≤ k := by
                  by_contra hlt
                  have hk1 : k = 1 := by omega
                  subst hk1; exact hne h1
                exact ⟨rfl, by omega⟩) 16 h d hv
            have := neg_le_abs (h - u); omega
        · set isPos : Bool := decide (pascalSig m 1 = 2)
          set B1 : ℤ × ℕ → Bool := fun p => decide (p = (16, 0))
          set H1 : ℤ × ℕ → Bool := fun p => decide (stripAllowed true p.1 = true) && patchH 3 isPos (p.1 - 16) p.2
          have hloc := strip_wall_left_local B H' B1 H1
            (fun h' d' hb' => by unfold B1 at hb'; rw [decide_eq_true_eq] at hb'; rcases Prod.mk.inj hb' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
            (fun h' d' hd' hle => by
              unfold B1
              cases hv : B (h', d') with
              | true =>
                obtain ⟨rfl, k, hkpos, rfl, hne⟩ := (hB h' d').mp hv
                have hpar := (pascalSig_supp m k hne).2.2
                have hk1 : k = 1 := by omega
                subst hk1; decide
              | false =>
                symm; rw [Bool.eq_false_iff]; intro ht; rw [decide_eq_true_eq] at ht
                rcases Prod.mk.inj ht with ⟨rfl, rfl⟩
                have : B (16, 0) = true := (hB 16 0).mpr ⟨rfl, 1, by decide, by ring, h1⟩
                rw [this] at hv; exact Bool.noConfusion hv)
            (fun h' d' hd' hle => by
              unfold H' H1; dsimp only
              set k0 := 2 * ((h' + 16 - 16 * ((m : ℤ) % 2)) / 32) + (m : ℤ) % 2
              by_cases hwin : 2 ≤ h' ∧ h' ≤ 30
              · have hmz : (m : ℤ) % 2 = 1 := by omega
                have hk0_eq : k0 = 1 := by unfold k0; omega
                have hall' : stripAllowed true h' = true := by
                  unfold stripAllowed
                  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]
                  right; omega
                rw [hk0_eq, hall']
                simp only [mul_one, show (0 : ℤ) < 1 by decide, h1, ne_eq, not_false_eq_true,
                  show -14 ≤ h' - 16 by omega, show h' - 16 ≤ 14 by omega,
                  decide_true, Bool.true_and, ↓reduceIte]; rfl
              · have hfar : patchH 3 isPos (h' - 16) d' = false := by
                  unfold patchH; rw [if_neg (by omega)]
                rw [hfar, Bool.and_false]
                split_ifs with hc
                · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                  have hk0_odd : k0 % 2 = 1 := by unfold k0; omega
                  omega
                · rfl)
            16 le_rfl h d hd (by omega)
          rw [hloc.1, strip_wall_one_seed_16 isPos h hh1 hh d hd]
    constructor
    · intro h d
      by_cases hd14 : d ≤ 14
      · rw [herase.1 (h, d)]
        by_cases hh16 : 16 ≤ h
        · rw [(hwnr h d hd14 (by omega)).1, hfree.2.2.1 h d]
          constructor
          · rintro ⟨rfl, k, rfl, hne⟩
            have hkpos : 0 < k := by omega
            rw [wallSig_next hm1 k hkpos] at hne
            exact ⟨rfl, k, hkpos, rfl, hne⟩
          · rintro ⟨rfl, k, hkpos, rfl, hne⟩
            exact ⟨rfl, k, rfl, by rwa [wallSig_next hm1 k hkpos]⟩
        · rw [hleft0 h (by omega) d hd14]
          constructor
          · intro h'; exact Bool.noConfusion h'
          · rintro ⟨rfl, k, hkpos, rfl, hne⟩
            have hpar := (pascalSig_supp (m + 1) k hne).2.2
            omega
      · constructor
        · intro hb; exfalso; simp only [stripEvolve, stripStepB, hd14, decide_false, Bool.false_and] at hb
          exact Bool.noConfusion hb
        · rintro ⟨rfl, _⟩; exact (hd14 (Nat.zero_le 14)).elim
    · intro k hkpos hne u d hu1 hu2 hd
      have hpar := (pascalSig_supp (m + 1) k hne).2.2
      have hk2 : 2 ≤ k := by omega
      rw [herase.2 (16 * k + u) d hd, (hwnr (16 * k + u) d hd (by omega)).2]
      have hne' : nextSig (wallSig m) k ≠ 0 := by rwa [wallSig_next hm1 k hkpos]
      rw [hfree.2.2.2 k hne' u d hu1 hu2 hd, wallSig_next hm1 k hkpos]

lemma copy_wall_sig {k : ℕ} (hk : 8 ≤ k) :
    ∀ m ≥ 1, 3 * (16 * m) < 2 ^ k →
      WallSigMatches m (copyStripB (2 ^ k) (16 * m)) (copyStripH (2 ^ k) (16 * m)) := by
  set T : ℕ := 2 ^ k
  intro m hm hlt
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      change WallSigMatches 1 (copyStripB T 16) (copyStripH T 16)
      have hc16 := copyBox_matches hk 16 (by decide)
      have hv := copyDiag16_verified
      unfold checkCopyDiag16 at hv
      constructor
      · intro h d
        by_cases hvalid : d ≤ 14 ∧ stripAllowed true h = true ∧ (h + (d : ℤ) - 3 * ((16 : ℕ) : ℤ)) % 2 = 0
        · obtain ⟨hd14, hall, hpar⟩ := hvalid
          set x : ℤ := (h + (d : ℤ) - 48) / 2
          set y : ℤ := (h - (d : ℤ) + 48) / 2
          have hxy_eq : ((h + (d : ℤ) - 3 * ((16 : ℕ) : ℤ)) / 2, (h - (d : ℤ) + 3 * ((16 : ℕ) : ℤ)) / 2) = (x, y) := by
            apply Prod.ext <;> (unfold x y; omega)
          by_cases hxy32 : -32 ≤ x ∧ x ≤ 32 ∧ -32 ≤ y ∧ y ≤ 32
          · set rx : ℕ := (x + 32).toNat
            set ry : ℕ := (y + 32).toNat
            have h1 := List.all_eq_true.mp hv rx (List.mem_range.mpr (by unfold rx; omega))
            have h2 := List.all_eq_true.mp h1 ry (List.mem_range.mpr (by unfold ry; omega))
            have hix : 84 + rx = (x + 116).toNat := by unfold rx; omega
            have hiy : 84 + ry = (y + 116).toNat := by unfold ry; omega
            have hc1 : (decide (84 + rx + 48 < 84 + ry) || decide (84 + ry + 14 < 84 + rx + 48)) = false := by
              rw [Bool.or_eq_false_iff]; simp only [decide_eq_false_iff_not]; omega
            have hc2 : (!(84 + rx + (84 + ry) == 231 || decide (233 ≤ 84 + rx + (84 + ry)))) = false := by
              unfold stripAllowed at hall; simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hall
              have hok : (84 + rx + (84 + ry) == 231 || decide (233 ≤ 84 + rx + (84 + ry))) = true := by
                rw [Bool.or_eq_true]; simp only [beq_iff_eq, decide_eq_true_eq]; omega
              rw [hok]; rfl
            simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h2
            have hidx : (84 + ry) * boxPitch + (84 + rx) = boxIdx (x, y) := by
              unfold boxIdx boxOff; rw [hix, hiy]
            rw [hidx, hc16.2.1 x y (by omega) (by omega) (by omega) (by omega)] at h2
            unfold copyStripB
            simp only [hd14, hall, hpar, decide_true, Bool.true_and, hxy_eq]
            rw [h2.1]
            simp only [Bool.and_eq_true, beq_iff_eq]
            constructor
            · rintro ⟨hx100, hy148⟩
              exact ⟨by omega, 1, by decide, by omega, by decide⟩
            · rintro ⟨rfl, k', hk'pos, rfl, hne⟩
              have hk1 : k' = 1 := by
                unfold pascalSig at hne; by_cases h1' : k' = -1; omega
                by_cases h2' : k' = 1; exact h2'; simp [h1', h2'] at hne
              subst hk1; exact ⟨by omega, by omega⟩
          · have hB0 : copyStripB T 16 (h, d) = false := by
              unfold copyStripB; simp only [hd14, hall, hpar, decide_true, Bool.true_and, hxy_eq]
              cases hval : (copyBH T 16).1 (x, y) with
              | false => rfl
              | true =>
                exfalso; have hD := copyB_inD T 16 (x, y) hval
                have := abs_le.mp hD.1; have := abs_le.mp hD.2.1; dsimp only at *; omega
            rw [hB0]; constructor
            · intro h'; exact Bool.noConfusion h'
            · rintro ⟨rfl, k', hk'pos, rfl, hne⟩
              have hk1 : k' = 1 := by
                unfold pascalSig at hne; by_cases h1' : k' = -1; omega
                by_cases h2' : k' = 1; exact h2'; simp [h1', h2'] at hne
              subst hk1; omega
        · have hB0 : copyStripB T 16 (h, d) = false := by
            unfold copyStripB
            by_cases a : d ≤ 14 <;> by_cases b : stripAllowed true h = true <;> by_cases c : (h + (d : ℤ) - 3 * ((16 : ℕ) : ℤ)) % 2 = 0 <;> simp_all
          rw [hB0]; constructor
          · intro h'; exact Bool.noConfusion h'
          · rintro ⟨rfl, k', hk'pos, rfl, hne⟩
            have hk1 : k' = 1 := by
              unfold pascalSig at hne; by_cases h1' : k' = -1; omega
              by_cases h2' : k' = 1; exact h2'; simp [h1', h2'] at hne
            subst hk1
            exfalso; apply hvalid; refine ⟨by decide, ?_, by omega⟩
            unfold stripAllowed; decide
      · intro k' hk'pos hne u d hu1 hu2 hd
        have hk1 : k' = 1 := by
          unfold pascalSig at hne; by_cases h1' : k' = -1; omega
          by_cases h2' : k' = 1; exact h2'; simp [h1', h2'] at hne
        subst hk1
        have hpos2 : decide (pascalSig 1 1 = 2) = true := by decide
        rw [hpos2]
        by_cases hpar : (16 * 1 + u + (d : ℤ) - 3 * ((16 : ℕ) : ℤ)) % 2 = 0
        · set x : ℤ := (16 + u + (d : ℤ) - 48) / 2
          set y : ℤ := (16 + u - (d : ℤ) + 48) / 2
          have hxy_eq : ((16 * 1 + u + (d : ℤ) - 3 * ((16 : ℕ) : ℤ)) / 2,
              (16 * 1 + u - (d : ℤ) + 3 * ((16 : ℕ) : ℤ)) / 2) = (x, y) := by
            apply Prod.ext <;> (unfold x y; omega)
          have hall : stripAllowed true (16 * 1 + u) = true := by
            unfold stripAllowed
            simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]
            right; omega
          by_cases hxy32 : -32 ≤ x ∧ x ≤ 32 ∧ -32 ≤ y ∧ y ≤ 32
          · set rx : ℕ := (x + 32).toNat
            set ry : ℕ := (y + 32).toNat
            have h1 := List.all_eq_true.mp hv rx (List.mem_range.mpr (by unfold rx; omega))
            have h2 := List.all_eq_true.mp h1 ry (List.mem_range.mpr (by unfold ry; omega))
            have hix : 84 + rx = (x + 116).toNat := by unfold rx; omega
            have hiy : 84 + ry = (y + 116).toNat := by unfold ry; omega
            have hc1 : (decide (84 + rx + 48 < 84 + ry) || decide (84 + ry + 14 < 84 + rx + 48)) = false := by
              rw [Bool.or_eq_false_iff]; simp only [decide_eq_false_iff_not]; omega
            have hc2 : (!(84 + rx + (84 + ry) == 231 || decide (233 ≤ 84 + rx + (84 + ry)))) = false := by
              have hok : (84 + rx + (84 + ry) == 231 || decide (233 ≤ 84 + rx + (84 + ry))) = true := by
                rw [Bool.or_eq_true]; simp only [beq_iff_eq, decide_eq_true_eq]; omega
              rw [hok]; rfl
            have hc3 : (decide (234 ≤ 84 + rx + (84 + ry)) && decide (84 + rx + (84 + ry) ≤ 262)) = true := by
              rw [Bool.and_eq_true]; simp only [decide_eq_true_eq]; omega
            simp only [hc1, hc2, hc3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h2
            have hidx : (84 + ry) * boxPitch + (84 + rx) = boxIdx (x, y) := by
              unfold boxIdx boxOff; rw [hix, hiy]
            have hxy56 : inD 56 (x, y) := by
              unfold inD; dsimp only
              have a1 : |x| ≤ 32 := by rw [abs_le]; omega
              have a2 : |y| ≤ 32 := by rw [abs_le]; omega
              exact ⟨by omega, by omega, by omega⟩
            rw [hidx, hc16.2.2 (x, y) hxy56] at h2
            unfold copyStripH patchH
            simp only [hd, hall, hpar, hu1, hu2, and_self, decide_true, Bool.true_and, ↓reduceIte, hxy_eq]
            rw [h2.2]
            apply congrArg (originStripBits 3).2.testBit
            omega
          · -- `y > 32`: outside `D_16`, and `x + y = 16 + u ≥ 2 > 0`, so both sides are `false`!
            have hygt : 32 < y := by unfold x y at hxy32; unfold y; omega
            unfold copyStripH patchH
            simp only [hd, hall, hpar, hu1, hu2, and_self, decide_true, Bool.true_and, ↓reduceIte, hxy_eq]
            have hC0 : (copyBH T 16).2 (x, y) = false := by
              cases hv' : (copyBH T 16).2 (x, y) with
              | false => rfl
              | true =>
                exfalso
                have hnot0 : (copyBH T 0).2 (x, y) = false :=
                  copyH0_no_wall_m1_pos (by omega) (Or.inr (by unfold x y; omega))
                have hD := (copyH_inD_of_not_old hnot0 hv').2.1
                rw [abs_le] at hD; dsimp only at hD; omega
            have hm16 := originStripBits_matches (Or.inr rfl) 16 le_rfl
            set ix : ℕ := (u + 96).toNat
            have hix_le : ix ≤ 200 := by unfold ix; omega
            have hmH := (hm16.2 ix d hix_le hd).2
            have hh_eq : (ix : ℤ) - ((80 : ℕ) : ℤ) = 16 + u := by unfold ix; omega
            rw [hh_eq, (strip_base_bridge (Or.inr rfl) 16 (16 + u, d)).2] at hmH
            unfold baseStripH at hmH
            have hpar' : (16 + u + (d : ℤ) - 3 * ((16 : ℕ) : ℤ)) % 2 = 0 := by omega
            have hxy_eq2 : ((16 + u + (d : ℤ) - 3 * ((16 : ℕ) : ℤ)) / 2,
                (16 + u - (d : ℤ) + 3 * ((16 : ℕ) : ℤ)) / 2) = (x, y) := by
              apply Prod.ext <;> (unfold x y; omega)
            simp only [show ¬(3 = 2) by decide, ↓reduceIte, hd, hpar', decide_true, Bool.true_and, hxy_eq2] at hmH
            have hB0 : (baseBH 16).2 (x, y) = false := by
              cases hv' : (baseBH 16).2 (x, y) with
              | false => rfl
              | true =>
                exfalso
                have hD := (baseH_inD 16 (x, y) hv').2.1
                rw [abs_le] at hD; dsimp only at hD; omega
            rw [hB0] at hmH
            exact hC0.trans hmH.symm
        · -- Parity mismatch: both copyStripH and patchH (= originStripBits 3 at h=16+u) are false!
          unfold copyStripH; simp only [hpar, decide_false, Bool.and_false, Bool.false_and]
          symm; unfold patchH; simp only [hu1, hu2, hd, and_self, ↓reduceIte]
          have hm16 := originStripBits_matches (Or.inr rfl) 16 le_rfl
          set ix : ℕ := (u + 96).toNat
          have hix_le : ix ≤ 200 := by unfold ix; omega
          have hmH := (hm16.2 ix d hix_le hd).2
          have hh_eq : (ix : ℤ) - ((80 : ℕ) : ℤ) = 16 + u := by unfold ix; omega
          rw [hh_eq, (strip_base_bridge (Or.inr rfl) 16 (16 + u, d)).2] at hmH
          unfold originStripBits
          have hidx_eq : d * 208 + (u + 96).toNat = d * (200 + 8) + ix := rfl
          rw [hidx_eq, hmH]; unfold baseStripH
          have hpar' : ¬ ((16 + u + (d : ℤ) - 3 * ((16 : ℕ) : ℤ)) % 2 = 0) := by omega
          simp only [show ¬(3 = 2) by decide, ↓reduceIte, hpar', decide_false, Bool.and_false, Bool.false_and]
    · have hbridge := strip_copy_wall_bridge hk (16 * m + 16 - 16) (by omega)
      have heq1 : 16 * (m + 1) = 16 * m + 16 := by ring
      have heq2 : 16 + (16 * m + 16 - 16) = 16 * m + 16 := by omega
      have hbr_m := strip_copy_wall_bridge hk (16 * m - 16) (by omega)
      have heqm : 16 + (16 * m - 16) = 16 * m := by omega
      have hsplit : 16 * m + 16 - 16 = (16 * m - 16) + 16 := by omega
      have h16B : copyStripB T (16 * (m + 1)) = (stripEvolve 3 true (copyStripB T (16 * m)) (copyStripH T (16 * m)) 16).1 := by
        funext p
        rw [heq1, ← heq2, ← (hbridge p).1, hsplit, stripEvolve_add]
        have hB' : (stripEvolve 3 true (copyStripB T 16) (copyStripH T 16) (16 * m - 16)).1 = copyStripB T (16 * m) := by
          funext q; have h1 := (hbr_m q).1; rw [heqm] at h1; exact h1
        have hH' : (stripEvolve 3 true (copyStripB T 16) (copyStripH T 16) (16 * m - 16)).2 = copyStripH T (16 * m) := by
          funext q; have h2 := (hbr_m q).2; rw [heqm] at h2; exact h2
        rw [hB', hH']
      have h16H : copyStripH T (16 * (m + 1)) = (stripEvolve 3 true (copyStripB T (16 * m)) (copyStripH T (16 * m)) 16).2 := by
        funext p
        rw [heq1, ← heq2, ← (hbridge p).2, hsplit, stripEvolve_add]
        have hB' : (stripEvolve 3 true (copyStripB T 16) (copyStripH T 16) (16 * m - 16)).1 = copyStripB T (16 * m) := by
          funext q; have h1 := (hbr_m q).1; rw [heqm] at h1; exact h1
        have hH' : (stripEvolve 3 true (copyStripB T 16) (copyStripH T 16) (16 * m - 16)).2 = copyStripH T (16 * m) := by
          funext q; have h2 := (hbr_m q).2; rw [heqm] at h2; exact h2
        rw [hB', hH']
      rw [h16B, h16H]
      exact wall_block_step (by omega) (ih (by omega) (by omega))

/-! ### Part 3: Single-Seed Transfer for `0 ≤ r ≤ j - Q` (`Q = 4^m ≥ 64`) -/

/-- Monotonicity of `stripEvolve` marks `H` when `B` agrees identically at every step `0..r`! -/
lemma stripEvolve_H_mono {c : ℕ} (wall : Bool) (B0 H0 H0' : ℤ × ℕ → Bool)
    (hB_eq : ∀ s, (stripEvolve c wall B0 H0' s).1 = (stripEvolve c wall B0 H0 s).1)
    (hH_le : ∀ p, H0' p = true → H0 p = true) :
    ∀ s p, (stripEvolve c wall B0 H0' s).2 p = true → (stripEvolve c wall B0 H0 s).2 p = true := by
  intro s
  induction s with
  | zero => exact hH_le
  | succ s ih =>
    intro ⟨h, d⟩ hh
    simp only [stripEvolve, stripStepH, hB_eq s, Bool.and_eq_true, Bool.or_eq_true] at hh ⊢
    refine ⟨hh.1, ?_⟩
    rcases hh.2 with hp | hny
    · left
      exact ⟨hp.1, ih (h, d - c) hp.2⟩
    · exact Or.inr hny

/-- Master single-seed transfer theorem for `Q = 4^m` (`m ≥ 3`), `3 * j + 1 = 4 * Q`, `4 * Q ≤ 2 ^ k`:
    For all `0 ≤ r ≤ j - Q`, `h > 0`, `d ≤ 14`:
    1. `baseStripB 3 (Q + r) (h, d) = copyStripB (2 ^ k) (Q + r) (h, d)`
    2. `(singleSeedStrip r).2 (h - Q, d) = true → baseStripH 3 (Q + r) (h, d) = true ∧ copyStripH (2 ^ k) (Q + r) (h, d) = true`! -/
lemma single_seed_transfer {m j k : ℕ} (hm : 3 ≤ m) (hj : 3 * j + 1 = 4 * 4 ^ m)
    (hkQ : 4 * 4 ^ m ≤ 2 ^ k) :
    let Q : ℕ := 4 ^ m
    let T : ℕ := 2 ^ k
    ∀ r ≤ j - Q, ∀ h : ℤ, 1 ≤ h → ∀ d ≤ 14,
      baseStripB 3 (Q + r) (h, d) = copyStripB T (Q + r) (h, d) ∧
      ((singleSeedStrip r).2 (h - (Q : ℤ), d) = true →
        baseStripH 3 (Q + r) (h, d) = true ∧ copyStripH T (Q + r) (h, d) = true) := by
  intro Q T
  have hQ64 : 64 ≤ Q := by unfold Q; exact le_trans (by decide : 64 ≤ 4 ^ 3) (Nat.pow_le_pow_right (by decide) hm)
  have hk8 : 8 ≤ k := by
    have : 2 ^ 8 ≤ 2 ^ k := le_trans (by decide : 2 ^ 8 ≤ 256) (le_trans (by omega : 256 ≤ 4 * Q) hkQ)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this
  have hQ_pow2 : Q = 16 * 2 ^ (2 * m - 4) := by
    unfold Q
    have h4 : (4 : ℕ) ^ m = 2 ^ (2 * m) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
    rw [h4]
    calc 2 ^ (2 * m) = 2 ^ (4 + (2 * m - 4)) := by congr 1; omega
      _ = 2 ^ 4 * 2 ^ (2 * m - 4) := pow_add 2 4 (2 * m - 4)
      _ = 16 * 2 ^ (2 * m - 4) := by rfl
  have h2m4 : 2 ≤ 2 * m - 4 := by omega
  have h3j_lt : 3 * j < T := by unfold T; omega
  have hr_bnd : (j - Q : ℕ) + 14 < Q := by omega
  -- Signatures at `s = Q`:
  have hbaseQ := base_strip_sig (Or.inr rfl) (2 ^ (2 * m - 4)) Nat.one_le_two_pow
  rw [← hQ_pow2] at hbaseQ
  have hcopyQ := copy_wall_sig hk8 (2 ^ (2 * m - 4)) Nat.one_le_two_pow (by rw [← hQ_pow2]; omega)
  rw [← hQ_pow2] at hcopyQ
  have hpsQ := pascalSig_pow2 (2 * m - 4)
  have h2m4_ne : 2 * m - 4 ≠ 0 := by omega
  have hQz : (Q : ℤ) = 16 * (2 : ℤ) ^ (2 * m - 4) := by exact_mod_cast hQ_pow2
  have h2p_ne : (2 : ℤ) ^ (2 * m - 4) ≠ -(2 : ℤ) ^ (2 * m - 4) := by
    have : (0 : ℤ) < (2 : ℤ) ^ (2 * m - 4) := by positivity
    omega
  -- Define shifted singleSeed initial state (only seed at `+Q`, patch at `+Q`):
  set ssB : ℤ × ℕ → Bool := fun p => singleSeedInitB (p.1 - (Q : ℤ), p.2)
  set ssH : ℤ × ℕ → Bool := fun p => singleSeedInitH (p.1 - (Q : ℤ), p.2)
  -- And base erased initial state (seeds at `-Q` and `+Q`, patches at `-Q` and `+Q`):
  set bQ_B := (stripEvolve 3 false stripOrigin stripOrigin Q).1
  set bQ_H := (stripEvolve 3 false stripOrigin stripOrigin Q).2
  set bQ_H' : ℤ × ℕ → Bool := fun p =>
    (decide (-14 ≤ p.1 + (Q : ℤ)) && decide (p.1 + (Q : ℤ) ≤ 14) && patchH 3 false (p.1 + (Q : ℤ)) p.2) ||
    (decide (-14 ≤ p.1 - (Q : ℤ)) && decide (p.1 - (Q : ℤ) ≤ 14) && patchH 3 true (p.1 - (Q : ℤ)) p.2)
  set cQ_B := copyStripB T Q
  set cQ_H := copyStripH T Q
  -- Check `bQ_B` has seeds ONLY at `-Q` and `+Q`, and `cQ_B = ssB`!
  have hbQ_B_supp : ∀ h d, bQ_B (h, d) = true → d = 0 ∧ (h = -(Q : ℤ) ∨ h = (Q : ℤ)) := by
    intro h d hb
    obtain ⟨rfl, k', rfl, hne⟩ := hbaseQ.2.2.1 h d |>.mp hb
    rw [hpsQ] at hne; simp only [h2m4_ne, ↓reduceIte] at hne
    by_cases h1 : k' = -(2 : ℤ) ^ (2 * m - 4)
    · exact ⟨rfl, Or.inl (by rw [h1, hQz]; ring)⟩
    · by_cases h2 : k' = (2 : ℤ) ^ (2 * m - 4)
      · exact ⟨rfl, Or.inr (by rw [h2, hQz])⟩
      · simp [h1, h2] at hne
  have hcQ_B_eq : cQ_B = ssB := by
    funext ⟨h, d⟩; unfold cQ_B ssB singleSeedInitB
    cases hv : copyStripB T Q (h, d) with
    | true =>
      obtain ⟨rfl, k', hk'pos, rfl, hne⟩ := hcopyQ.1 h d |>.mp hv
      rw [hpsQ] at hne; simp only [h2m4_ne, ↓reduceIte] at hne
      have hne1 : k' ≠ -(2 : ℤ) ^ (2 * m - 4) := by
        have : (0 : ℤ) < (2 : ℤ) ^ (2 * m - 4) := by positivity
        omega
      simp only [hne1, ↓reduceIte] at hne
      have hk_eq : k' = (2 : ℤ) ^ (2 * m - 4) := by by_contra h'; simp [h'] at hne
      subst hk_eq; symm; rw [decide_eq_true_eq]
      exact Prod.ext (by dsimp only; rw [hQz]; ring) rfl
    | false =>
      symm; rw [Bool.eq_false_iff]; intro ht; rw [decide_eq_true_eq] at ht
      rcases Prod.mk.inj ht with ⟨hh, rfl⟩
      have htrue : copyStripB T Q (h, 0) = true := by
        rw [hcopyQ.1]
        refine ⟨rfl, (2 : ℤ) ^ (2 * m - 4), by positivity, by rw [← hQz]; omega, ?_⟩
        rw [hpsQ]
        simp [h2m4_ne, h2p_ne]
      rw [htrue] at hv; exact Bool.noConfusion hv
  -- Check `ssH (h, d) = patchH 3 true (h - Q) d`!
  have hssH_eq : ∀ h d, ssH (h, d) = patchH 3 true (h - (Q : ℤ)) d := by
    intro h d; unfold ssH singleSeedInitH patchH; dsimp only; rfl
  -- Check `bQ_H'` agrees with `bQ_H` near `{-Q, +Q}` and `bQ_H' ≤ bQ_H`:
  have hbQ_erase := strip_erase_marks (Or.inr rfl) false bQ_B bQ_H bQ_H'
    (fun u => u = -(Q : ℤ) ∨ u = (Q : ℤ)) hbQ_B_supp
    (fun h d hd ⟨u, hu, hdist⟩ => by
      have hdist' := abs_le.mp hdist
      unfold bQ_H'
      rcases hu with rfl | rfl
      · have hne : pascalSig (2 ^ (2 * m - 4)) (-(2 : ℤ) ^ (2 * m - 4)) ≠ 0 := by
          rw [hpsQ]; simp [h2m4_ne]
        have hpos_f : decide (pascalSig (2 ^ (2 * m - 4)) (-(2 : ℤ) ^ (2 * m - 4)) = 2) = false := by
          rw [hpsQ]; simp [h2m4_ne]
        have hH0 := hbaseQ.2.2.2 (-(2 : ℤ) ^ (2 * m - 4)) hne (h + (Q : ℤ)) d (by omega) (by omega) hd
        have heq : 16 * (-(2 : ℤ) ^ (2 * m - 4)) + (h + (Q : ℤ)) = h := by rw [hQz]; ring
        rw [heq, hpos_f] at hH0
        have hfar_b : (decide (-14 ≤ h - (Q : ℤ)) && decide (h - (Q : ℤ) ≤ 14)) = false := by
          rw [decide_eq_false (by omega : ¬ (-14 ≤ h - (Q : ℤ))), Bool.false_and]
        simp only [show -14 ≤ h + (Q : ℤ) by omega, show h + (Q : ℤ) ≤ 14 by omega, decide_true, Bool.true_and,
          hfar_b, Bool.false_and, Bool.or_false]
        exact hH0
      · have hne : pascalSig (2 ^ (2 * m - 4)) ((2 : ℤ) ^ (2 * m - 4)) ≠ 0 := by
          rw [hpsQ]; simp [h2m4_ne, h2p_ne]
        have hpos_t : decide (pascalSig (2 ^ (2 * m - 4)) ((2 : ℤ) ^ (2 * m - 4)) = 2) = true := by
          rw [hpsQ]; simp [h2m4_ne, h2p_ne]
        have hH0 := hbaseQ.2.2.2 ((2 : ℤ) ^ (2 * m - 4)) hne (h - (Q : ℤ)) d (by omega) (by omega) hd
        have heq : 16 * ((2 : ℤ) ^ (2 * m - 4)) + (h - (Q : ℤ)) = h := by rw [hQz]; ring
        rw [heq, hpos_t] at hH0
        have hfar_b : (decide (-14 ≤ h + (Q : ℤ)) && decide (h + (Q : ℤ) ≤ 14)) = false := by
          rw [decide_eq_false (by omega : ¬ (h + (Q : ℤ) ≤ 14)), Bool.and_false]
        simp only [hfar_b, Bool.false_and, Bool.false_or,
          show -14 ≤ h - (Q : ℤ) by omega, show h - (Q : ℤ) ≤ 14 by omega, decide_true, Bool.true_and]
        exact hH0)
  have hbQ_H'_le : ∀ p, bQ_H' p = true → bQ_H p = true := by
    intro ⟨h, d⟩ hh
    unfold bQ_H' at hh; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hh
    rcases hh with ⟨⟨hl, hr⟩, hpat⟩ | ⟨⟨hl, hr⟩, hpat⟩
    · have hd : d ≤ 14 := by
        unfold patchH at hpat
        by_cases hc : -14 ≤ h + (Q : ℤ) ∧ h + (Q : ℤ) ≤ 14 ∧ d ≤ 14
        · exact hc.2.2
        · rw [if_neg hc] at hpat; exact Bool.noConfusion hpat
      have hne : pascalSig (2 ^ (2 * m - 4)) (-(2 : ℤ) ^ (2 * m - 4)) ≠ 0 := by rw [hpsQ]; simp [h2m4_ne]
      have hpos_f : decide (pascalSig (2 ^ (2 * m - 4)) (-(2 : ℤ) ^ (2 * m - 4)) = 2) = false := by rw [hpsQ]; simp [h2m4_ne]
      have hH0 := hbaseQ.2.2.2 (-(2 : ℤ) ^ (2 * m - 4)) hne (h + (Q : ℤ)) d hl hr hd
      have heq : 16 * (-(2 : ℤ) ^ (2 * m - 4)) + (h + (Q : ℤ)) = h := by rw [hQz]; ring
      rw [heq, hpos_f] at hH0; exact hH0.trans hpat
    · have hd : d ≤ 14 := by
        unfold patchH at hpat
        by_cases hc : -14 ≤ h - (Q : ℤ) ∧ h - (Q : ℤ) ≤ 14 ∧ d ≤ 14
        · exact hc.2.2
        · rw [if_neg hc] at hpat; exact Bool.noConfusion hpat
      have hne : pascalSig (2 ^ (2 * m - 4)) ((2 : ℤ) ^ (2 * m - 4)) ≠ 0 := by
        rw [hpsQ]; simp [h2m4_ne, h2p_ne]
      have hpos_t : decide (pascalSig (2 ^ (2 * m - 4)) ((2 : ℤ) ^ (2 * m - 4)) = 2) = true := by
        rw [hpsQ]; simp [h2m4_ne, h2p_ne]
      have hH0 := hbaseQ.2.2.2 ((2 : ℤ) ^ (2 * m - 4)) hne (h - (Q : ℤ)) d hl hr hd
      have heq : 16 * ((2 : ℤ) ^ (2 * m - 4)) + (h - (Q : ℤ)) = h := by rw [hQz]; ring
      rw [heq, hpos_t] at hH0; exact hH0.trans hpat
  -- Check `ssH` agrees with `cQ_H` near `{+Q}` and `ssH ≤ cQ_H`:
  have hcQ_erase := strip_erase_marks (Or.inr rfl) true cQ_B cQ_H ssH
    (fun u => u = (Q : ℤ))
    (fun h d hb => by rw [hcQ_B_eq] at hb; unfold ssB singleSeedInitB at hb; rw [decide_eq_true_eq] at hb; rcases Prod.mk.inj hb with ⟨hh, rfl⟩; exact ⟨rfl, by omega⟩)
    (fun h d hd ⟨u, hu, hdist⟩ => by
      subst hu; have hdist' := abs_le.mp hdist
      have hne : pascalSig (2 ^ (2 * m - 4)) ((2 : ℤ) ^ (2 * m - 4)) ≠ 0 := by
        rw [hpsQ]; simp [h2m4_ne, h2p_ne]
      have hpos_t : decide (pascalSig (2 ^ (2 * m - 4)) ((2 : ℤ) ^ (2 * m - 4)) = 2) = true := by
        rw [hpsQ]; simp [h2m4_ne, h2p_ne]
      have hH0 := hcopyQ.2 ((2 : ℤ) ^ (2 * m - 4)) (by positivity) hne (h - (Q : ℤ)) d (by omega) (by omega) hd
      have heq : 16 * ((2 : ℤ) ^ (2 * m - 4)) + (h - (Q : ℤ)) = h := by rw [hQz]; ring
      rw [heq, hpos_t] at hH0; rw [hssH_eq]; exact hH0)
  have hssH_le_cQ : ∀ p, ssH p = true → cQ_H p = true := by
    intro ⟨h, d⟩ hh
    rw [hssH_eq] at hh; unfold patchH at hh
    by_cases hc : -14 ≤ h - (Q : ℤ) ∧ h - (Q : ℤ) ≤ 14 ∧ d ≤ 14
    · rw [if_pos hc] at hh
      have hne : pascalSig (2 ^ (2 * m - 4)) ((2 : ℤ) ^ (2 * m - 4)) ≠ 0 := by
        rw [hpsQ]; simp [h2m4_ne, h2p_ne]
      have hpos_t : decide (pascalSig (2 ^ (2 * m - 4)) ((2 : ℤ) ^ (2 * m - 4)) = 2) = true := by
        rw [hpsQ]; simp [h2m4_ne, h2p_ne]
      have hH0 := hcopyQ.2 ((2 : ℤ) ^ (2 * m - 4)) (by positivity) hne (h - (Q : ℤ)) d hc.1 hc.2.1 hc.2.2
      have heq : 16 * ((2 : ℤ) ^ (2 * m - 4)) + (h - (Q : ℤ)) = h := by rw [hQz]; ring
      rw [heq, hpos_t] at hH0
      exact hH0.trans (by unfold patchH; rw [if_pos hc]; exact hh)
    · rw [if_neg hc] at hh; exact Bool.noConfusion hh
  -- Compare `stripEvolve 3 false bQ_B bQ_H' r` vs `stripEvolve 3 false ssB ssH r` on `h > 0` (for `r ≤ j - Q`)!
  -- And compare `stripEvolve 3 true ssB ssH r` vs `stripEvolve 3 false ssB ssH r` on `h > 0`!
  -- Notice: for `N = j - Q`, `a = 1`, `a - N - 14 = 1 - (j - Q) - 14 > -Q + 14`? Wait: `j - Q + 14 < Q`,
  -- so `1 - (j - Q) - 14 > 1 - Q`, wait `-Q + 14` might be `> 1 - Q`!
  -- Check: `Q - (j - Q) - 14`: for `Q = 64`, `j - Q = 21`, so `Q - 21 - 14 = 29 > 14`!
  -- Even better: `bQ_B` and `ssB` agree on ALL `h > -Q`, and `bQ_H'` and `ssH` agree on ALL `h > -Q + 14`!
  -- And for `0 ≤ r ≤ j - Q`:
  --   `1 - (j - Q) - 14 = 1 - (Q - 1)/3 - 14 > -Q + 14` whenever `2*Q > 84`, i.e., `Q ≥ 43`! Since `Q ≥ 64`, `1 - 21 - 14 = -34 > -50 = -64 + 14`!!
  -- OH!! `strip_local` DIRECTLY APPLIES TO BOTH `bQ_H'` AND `cQ` WITH `a = 1, b = ...`!!
  have hcone_lo : -(Q : ℤ) + 15 ≤ 1 - ((j - Q : ℕ) : ℤ) - 14 := by omega
  have hbase_vs_ss : ∀ r ≤ j - Q, ∀ h : ℤ, 1 ≤ h → ∀ d ≤ 14,
      (stripEvolve 3 false bQ_B bQ_H' r).1 (h, d) = (stripEvolve 3 false ssB ssH r).1 (h, d) ∧
      (stripEvolve 3 false bQ_B bQ_H' r).2 (h, d) = (stripEvolve 3 false ssB ssH r).2 (h, d) := by
    intro r hr h hh d hd
    have hloc := strip_local (Or.inr rfl) false false bQ_B bQ_H' ssB ssH (j - Q) 1 h (Or.inl rfl)
      (fun h' d' hd' h1 _ => by
        have hgt : -(Q : ℤ) + 15 ≤ h' := by omega
        constructor
        · unfold ssB singleSeedInitB
          cases hv : bQ_B (h', d') with
          | true =>
            obtain ⟨rfl, rfl | rfl⟩ := hbQ_B_supp h' d' hv
            · omega
            · simp
          | false =>
            symm; rw [Bool.eq_false_iff]; intro ht; rw [decide_eq_true_eq] at ht
            rcases Prod.mk.inj ht with ⟨hh', rfl⟩
            have : bQ_B (h', 0) = true := by
              rw [hbaseQ.2.2.1]
              refine ⟨rfl, (2 : ℤ) ^ (2 * m - 4), by rw [← hQz]; omega, ?_⟩
              rw [hpsQ]; simp [h2m4_ne, h2p_ne]
            rw [this] at hv; exact Bool.noConfusion hv
        · unfold bQ_H'; rw [hssH_eq]
          have hfar : (decide (-14 ≤ h' + (Q : ℤ)) && decide (h' + (Q : ℤ) ≤ 14)) = false := by
            rw [decide_eq_false (by omega : ¬ (h' + (Q : ℤ) ≤ 14)), Bool.and_false]
          simp only [hfar, Bool.false_and, Bool.false_or]
          unfold patchH
          by_cases hw : -14 ≤ h' - (Q : ℤ) ∧ h' - (Q : ℤ) ≤ 14
          · simp [hw.1, hw.2, hd']
          · have hfb : (decide (-14 ≤ h' - (Q : ℤ)) && decide (h' - (Q : ℤ) ≤ 14)) = false := by
              by_cases a : -14 ≤ h' - (Q : ℤ)
              · rw [decide_eq_false (by omega : ¬ (h' - (Q : ℤ) ≤ 14)), Bool.and_false]
              · rw [decide_eq_false a, Bool.false_and]
            have hnot : ¬ (-14 ≤ h' - (Q : ℤ) ∧ h' - (Q : ℤ) ≤ 14 ∧ d' ≤ 14) := by omega
            rw [hfb, Bool.false_and, if_neg hnot])
      r hr h d hd (by omega) (by omega)
    exact hloc
  have hcopy_vs_ss : ∀ r ≤ j - Q, ∀ h : ℤ, 1 ≤ h → ∀ d ≤ 14,
      (stripEvolve 3 true ssB ssH r).1 (h, d) = (stripEvolve 3 false ssB ssH r).1 (h, d) ∧
      (stripEvolve 3 true ssB ssH r).2 (h, d) = (stripEvolve 3 false ssB ssH r).2 (h, d) := by
    -- All births of `ssB` stay on `h ≥ Q - r - d ≥ Q - (j - Q) - 14 ≥ 1`, so wall=true = wall=false EVERYWHERE!
    have hBpos : ∀ (w : Bool) (r : ℕ), r ≤ j - Q → ∀ h d, d ≤ 14 →
        (stripEvolve 3 w ssB ssH r).1 (h, d) = true → (Q : ℤ) - (r : ℤ) - (d : ℤ) ≤ h := by
      intro w r _ h d _ hb
      obtain ⟨u, hu, h1, _⟩ := strip_B_reach (Or.inr rfl) w ssB ssH (fun x => x = (Q : ℤ))
        (fun h' d' hb' => by unfold ssB singleSeedInitB at hb'; rw [decide_eq_true_eq] at hb'; rcases Prod.mk.inj hb' with ⟨hh', rfl⟩; exact ⟨rfl, by omega⟩)
        r h d hb
      subst hu; have := neg_le_abs (h - (Q : ℤ)); omega
    have hall_eq : ∀ r ≤ j - Q, ∀ h d, d ≤ 14 →
        (stripEvolve 3 true ssB ssH r).1 (h, d) = (stripEvolve 3 false ssB ssH r).1 (h, d) ∧
        (stripEvolve 3 true ssB ssH r).2 (h, d) = (stripEvolve 3 false ssB ssH r).2 (h, d) := by
      intro r hr
      induction r with
      | zero => intro h d _; exact ⟨rfl, rfl⟩
      | succ r ih =>
        intro h d hd
        have ihs := ih (by omega)
        by_cases hh1 : 1 ≤ h
        · have hall : stripAllowed true h = stripAllowed false h := by unfold stripAllowed; simp [hh1]
          have hcnt : stripHitCount 3 (stripEvolve 3 true ssB ssH r).1 h d =
              stripHitCount 3 (stripEvolve 3 false ssB ssH r).1 h d := by
            unfold stripHitCount; congr 1; apply List.filter_congr
            intro mo _; by_cases hmd : mo.2 ≤ d
            · simp only [hmd, decide_true, Bool.true_and]; exact (ihs (h - mo.1) (d - mo.2) (by omega)).1
            · simp [hmd]
          have hany : (stripMoves 3).any (fun mo => decide (mo.2 ≤ d) && (stripEvolve 3 true ssB ssH r).1 (h - mo.1, d - mo.2)) =
              (stripMoves 3).any (fun mo => decide (mo.2 ≤ d) && (stripEvolve 3 false ssB ssH r).1 (h - mo.1, d - mo.2)) := by
            apply list_any_eq_of_mem; intro mo _; by_cases hmd : mo.2 ≤ d
            · simp only [hmd, decide_true, Bool.true_and]; exact (ihs (h - mo.1) (d - mo.2) (by omega)).1
            · simp [hmd]
          constructor
          · simp only [stripEvolve, stripStepB, hall, hcnt]
            by_cases h3 : 3 ≤ d
            · simp only [h3, decide_true, Bool.true_and, (ihs h (d - 3) (by omega)).2]
            · simp [h3]
          · simp only [stripEvolve, stripStepH, hall, hany]
            by_cases h3 : 3 ≤ d
            · simp only [h3, decide_true, Bool.true_and, (ihs h (d - 3) (by omega)).2]
            · simp [h3]
        · have hnoB : ∀ w mo, mo ∈ stripMoves 3 → mo.2 ≤ d →
              (stripEvolve 3 w ssB ssH r).1 (h - mo.1, d - mo.2) = false := by
            intro w mo hmo hmd
            cases hv : (stripEvolve 3 w ssB ssH r).1 (h - mo.1, d - mo.2) with
            | false => rfl
            | true =>
              exfalso; have hge := hBpos w r (by omega) _ _ (by omega) hv
              obtain ⟨mb1, _, _⟩ := stripMoves_bounds (Or.inr rfl) hmo
              have hm1 := abs_le.mp mb1
              have hdcast : ((d - mo.2 : ℕ) : ℤ) = (d : ℤ) - (mo.2 : ℤ) := Nat.cast_sub hmd
              rw [hdcast] at hge; omega
          have hcnt0 : ∀ w, stripHitCount 3 (stripEvolve 3 w ssB ssH r).1 h d = 0 := by
            intro w; unfold stripHitCount
            have : (stripMoves 3).filter (fun mo => decide (mo.2 ≤ d) && (stripEvolve 3 w ssB ssH r).1 (h - mo.1, d - mo.2)) = [] := by
              rw [List.filter_eq_nil_iff]; intro mo hmo ht
              simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; rw [hnoB w mo hmo ht.1] at ht; exact Bool.noConfusion ht.2
            rw [this]; rfl
          have hany0 : ∀ w, (stripMoves 3).any (fun mo => decide (mo.2 ≤ d) && (stripEvolve 3 w ssB ssH r).1 (h - mo.1, d - mo.2)) = false := by
            intro w; rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
            rcases hA with ⟨mo, hmo, ht⟩; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
            rw [hnoB w mo hmo ht.1] at ht; exact Bool.noConfusion ht.2
          have hH0_s : ∀ w u, u ≤ r → ∀ d' ≤ 14, (stripEvolve 3 w ssB ssH u).2 (h, d') = false := by
            intro w u hu
            induction u with
            | zero => intro d' _; dsimp only [stripEvolve]; rw [hssH_eq]; unfold patchH; rw [if_neg (by omega)]
            | succ u ihu =>
              intro d' hd'
              simp only [stripEvolve, stripStepH]
              have hany_u : (stripMoves 3).any (fun mo => decide (mo.2 ≤ d') && (stripEvolve 3 w ssB ssH u).1 (h - mo.1, d' - mo.2)) = false := by
                rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
                rcases hA with ⟨mo, hmo, ht⟩; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
                have hge := hBpos w u (by omega) _ _ (by omega) ht.2
                obtain ⟨mb1, _, _⟩ := stripMoves_bounds (Or.inr rfl) hmo
                have hm1 := abs_le.mp mb1
                have hdcast : ((d' - mo.2 : ℕ) : ℤ) = (d' : ℤ) - (mo.2 : ℤ) := Nat.cast_sub ht.1
                rw [hdcast] at hge; omega
              rw [hany_u, Bool.or_false]
              by_cases h3 : 3 ≤ d'
              · simp [h3, ihu (by omega) (d' - 3) (by omega)]
              · simp [h3]
          constructor
          · simp only [stripEvolve, stripStepB, hcnt0]; simp
          · simp only [stripEvolve, stripStepH, hany0, Bool.or_false]
            by_cases h3 : 3 ≤ d
            · simp [h3, hH0_s true r le_rfl (d - 3) (by omega), hH0_s false r le_rfl (d - 3) (by omega)]
            · simp [h3]
    exact fun r hr h _ d hd => hall_eq r hr h d hd
  -- Combine everything for `r ≤ j - Q`, `1 ≤ h`, `d ≤ 14`!
  intro r hr h hh d hd
  have htr_ss := strip_translate 3 singleSeedInitB singleSeedInitH (-(Q : ℤ)) r h d
  have hss_eq_B : (stripEvolve 3 false ssB ssH r).1 (h, d) = (singleSeedStrip r).1 (h - (Q : ℤ), d) := by
    have e1 : (fun p : ℤ × ℕ => singleSeedInitB (p.1 + -(Q : ℤ), p.2)) = ssB := by funext ⟨a, b⟩; unfold ssB; apply congrArg singleSeedInitB; exact Prod.ext (by ring) rfl
    have e2 : (fun p : ℤ × ℕ => singleSeedInitH (p.1 + -(Q : ℤ), p.2)) = ssH := by funext ⟨a, b⟩; unfold ssH; apply congrArg singleSeedInitH; exact Prod.ext (by ring) rfl
    rw [← e1, ← e2]; simpa [singleSeedStrip, sub_eq_add_neg] using htr_ss.1
  have hss_eq_H : (stripEvolve 3 false ssB ssH r).2 (h, d) = (singleSeedStrip r).2 (h - (Q : ℤ), d) := by
    have e1 : (fun p : ℤ × ℕ => singleSeedInitB (p.1 + -(Q : ℤ), p.2)) = ssB := by funext ⟨a, b⟩; unfold ssB; apply congrArg singleSeedInitB; exact Prod.ext (by ring) rfl
    have e2 : (fun p : ℤ × ℕ => singleSeedInitH (p.1 + -(Q : ℤ), p.2)) = ssH := by funext ⟨a, b⟩; unfold ssH; apply congrArg singleSeedInitH; exact Prod.ext (by ring) rfl
    rw [← e1, ← e2]; simpa [singleSeedStrip, sub_eq_add_neg] using htr_ss.2
  -- Bridge `baseStrip` and `copyStrip` at `Q + r` to `stripEvolve` starting from `Q`:
  have hbase_r : baseStripB 3 (Q + r) (h, d) = (stripEvolve 3 false bQ_B bQ_H r).1 (h, d) ∧
      baseStripH 3 (Q + r) (h, d) = (stripEvolve 3 false bQ_B bQ_H r).2 (h, d) := by
    have hb := strip_base_bridge (Or.inr rfl) (Q + r) (h, d)
    rw [stripEvolve_add] at hb
    exact ⟨hb.1.symm, hb.2.symm⟩
  have hcopy_r : copyStripB T (Q + r) (h, d) = (stripEvolve 3 true cQ_B cQ_H r).1 (h, d) ∧
      copyStripH T (Q + r) (h, d) = (stripEvolve 3 true cQ_B cQ_H r).2 (h, d) := by
    have hc1 := strip_copy_wall_bridge hk8 (Q - 16 + r) (by omega) (h, d)
    have hcQ := strip_copy_wall_bridge hk8 (Q - 16) (by omega)
    have hadd1 : 16 + (Q - 16 + r) = Q + r := by omega
    have hadd2 : 16 + (Q - 16) = Q := by omega
    rw [hadd1, stripEvolve_add] at hc1
    have hB' : (stripEvolve 3 true (copyStripB T 16) (copyStripH T 16) (Q - 16)).1 = cQ_B := by
      funext q; unfold cQ_B; have h1 := (hcQ q).1; rw [hadd2] at h1; exact h1
    have hH' : (stripEvolve 3 true (copyStripB T 16) (copyStripH T 16) (Q - 16)).2 = cQ_H := by
      funext q; unfold cQ_H; have h2 := (hcQ q).2; rw [hadd2] at h2; exact h2
    rw [hB', hH'] at hc1
    exact ⟨hc1.1.symm, hc1.2.symm⟩
  constructor
  · rw [hbase_r.1, (hbQ_erase r).1 (h, d), (hbase_vs_ss r hr h hh d hd).1,
        hcopy_r.1, (hcQ_erase r).1 (h, d), hcQ_B_eq, (hcopy_vs_ss r hr h hh d hd).1]
  · intro hss
    rw [← hss_eq_H] at hss
    constructor
    · rw [hbase_r.2]
      apply stripEvolve_H_mono false bQ_B bQ_H bQ_H' (fun s => funext (fun p => ((hbQ_erase s).1 p).symm)) hbQ_H'_le r (h, d)
      rw [(hbase_vs_ss r hr h hh d hd).2]; exact hss
    · rw [hcopy_r.2]
      apply stripEvolve_H_mono true cQ_B cQ_H ssH (fun s => funext (fun p => ((hcQ_erase s).1 p).symm)) hssH_le_cQ r (h, d)
      rw [hcQ_B_eq, (hcopy_vs_ss r hr h hh d hd).2]; exact hss

end BentDiag


namespace BentFinal

open BentCore BentCorner BentBox BentPart3 BentStrip BentStripBits BentTurned BentExterior BentDiag

def inBent (Q : ℕ) (p : Cell) : Prop :=
  0 ≤ 2 * p.1 + p.2 ∨ 3 * (Q : ℤ) ≤ p.1 + 2 * p.2

/-- Master edge induction on `16 ≤ s ≤ j` for `inD s p ∧ inBent Q p`. -/
lemma bent_copy_eq {m j k : ℕ} (hm : 3 ≤ m) (hj : 3 * j + 1 = 4 * 4 ^ m)
    (hkQ : 4 * 4 ^ m ≤ 2 ^ k) :
    let Q : ℕ := 4 ^ m
    let T : ℕ := 2 ^ k
    ∀ s, 16 ≤ s → s ≤ j → ∀ p : Cell, inD s p → inBent Q p →
      (baseBH s).1 p = (copyBH T s).1 p ∧
      (isBadHole p = false → (baseBH s).2 p = (copyBH T s).2 p) := by
  intro Q T
  have hQ64 : 64 ≤ Q := by unfold Q; exact le_trans (by decide : 64 ≤ 4 ^ 3) (Nat.pow_le_pow_right (by decide) hm)
  have hk8 : 8 ≤ k := by
    have : 2 ^ 8 ≤ 2 ^ k := le_trans (by decide : 2 ^ 8 ≤ 256) (le_trans (by omega : 256 ≤ 4 * Q) hkQ)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this
  have h3j_lt : 3 * j < T := by unfold T; omega
  have hj85 : 85 ≤ j := by omega
  -- Helper: any `p ∈ D_j ∩ inBent Q` with `p ≠ (0, 0)` has `0 < p.1 ∨ 0 < p.1 + p.2` (hence no old mark)!
  have hno_old : ∀ p : Cell, inD j p → inBent Q p → p ≠ (0, 0) → (copyBH T 0).2 p = false := by
    intro p hDj hbent hne
    rcases hbent with h2xy | hcap
    · exact copyH_zero_false_of_pos_halfplane h2xy hne
    · have hy2j := abs_le.mp hDj.2.1
      have hpos : 1 ≤ p.1 + p.2 := by omega
      exact copyH0_no_wall_m1_pos (by omega) (Or.inr hpos)
  -- Induction on `r = s - 16`:
  intro s hs16 hsj
  obtain ⟨r, rfl⟩ : ∃ r, s = 16 + r := ⟨s - 16, by omega⟩
  clear hs16
  induction r with
  | zero =>
    intro p hD16 hbent
    have h2xy : 0 ≤ 2 * p.1 + p.2 := by
      rcases hbent with h | hcap
      · exact h
      · exfalso
        have hx := abs_le.mp hD16.1
        have hy := abs_le.mp hD16.2.1
        omega
    exact initial_agree_16 hk8 p h2xy
  | succ r ih =>
    intro p hD_succ hbent
    have hs16 : 16 ≤ 16 + r := by omega
    have hsj' : 16 + r ≤ j := by omega
    have ihs := ih hsj'
    have hsucc : 16 + (r + 1) = (16 + r) + 1 := by omega
    rw [hsucc] at hD_succ ⊢
    by_cases hbad : isBadHole p = true
    · exact ⟨badHole_B_eq hk8 p hbad _ (by omega), fun hnb => by rw [hbad] at hnb; exact Bool.noConfusion hnb⟩
    · have hnb : isBadHole p = false := by cases hv : isBadHole p <;> simp_all
      -- First check `(baseBH (16 + r)).2 p = (copyBH T (16 + r)).2 p`:
      have hHp_eq : (baseBH (16 + r)).2 p = (copyBH T (16 + r)).2 p := by
        by_cases hDs : inD (16 + r) p
        · exact (ihs p hDs hbent).2 hnb
        · have hbH : (baseBH (16 + r)).2 p = false := by
            cases hv : (baseBH (16 + r)).2 p with | false => rfl | true => exact (hDs (baseH_inD _ p hv)).elim
          have hne0 : p ≠ (0, 0) := by
            rintro rfl; apply hDs; unfold inD; dsimp only; simp; omega
          have hDj : inD j p := ⟨by have := hD_succ.1; omega, by have := hD_succ.2.1; omega, by have := hD_succ.2.2; omega⟩
          have hcH : (copyBH T (16 + r)).2 p = false := by
            cases hv : (copyBH T (16 + r)).2 p with
            | false => rfl
            | true => exact (hDs (copyH_inD_of_not_old (hno_old p hDj hbent hne0) hv)).elim
          exact hbH.trans hcH.symm
      -- If `p` is already marked at `16 + r` in both, we are done immediately!
      by_cases hHtrue : (baseBH (16 + r)).2 p = true
      · have hHcopy : (copyBH T (16 + r)).2 p = true := hHp_eq ▸ hHtrue
        refine ⟨?_, fun _ => ?_⟩
        · change (!((baseBH (16 + r)).2 p) && decide (hitCount (baseBH (16 + r)).1 p = 1)) =
            (!((copyBH T (16 + r)).2 p) && decide (hitCount (copyBH T (16 + r)).1 p = 1))
          rw [hHtrue, hHcopy]; rfl
        · change ((baseBH (16 + r)).2 p || knightList.any (fun d => (baseBH (16 + r)).1 (p + d))) =
            ((copyBH T (16 + r)).2 p || knightList.any (fun d => (copyBH T (16 + r)).1 (p + d)))
          rw [hHtrue, hHcopy]; rfl
      · have hHbase_f : (baseBH (16 + r)).2 p = false := by cases hv : (baseBH (16 + r)).2 p <;> simp_all
        have hHcopy_f : (copyBH T (16 + r)).2 p = false := hHp_eq ▸ hHbase_f
        -- Otherwise show every neighbor `p + d` has identical `B` at `16 + r`!
        have hnbr : ∀ d ∈ knightList, (baseBH (16 + r)).1 (p + d) = (copyBH T (16 + r)).1 (p + d) := by
          intro d hd
          set q := p + d
          by_cases hq_in : inBent Q q
          · by_cases hqD : inD (16 + r) q
            · exact (ihs q hqD hq_in).1
            · have hb0 : (baseBH (16 + r)).1 q = false := by
                cases hv : (baseBH (16 + r)).1 q with | false => rfl | true => exact (hqD (baseB_inD _ q hv)).elim
              have hc0 : (copyBH T (16 + r)).1 q = false := by
                cases hv : (copyBH T (16 + r)).1 q with | false => rfl | true => exact (hqD (copyB_inD T _ q hv)).elim
              exact hb0.trans hc0.symm
          · -- `q` is outside `inBent Q`, so `2*q.1 + q.2 < 0` AND `q.1 + 2*q.2 < 3*Q`!
            have hq_out1 : 2 * q.1 + q.2 < 0 := by unfold inBent at hq_in; omega
            have hq_out2 : q.1 + 2 * q.2 < 3 * (Q : ℤ) := by unfold inBent at hq_in; omega
            by_cases hp_hp : 0 ≤ 2 * p.1 + p.2
            · -- Straight edge!
              rcases straight_edge_ok hk8 (16 + r) hs16 p hp_hp hnb d hd hq_out1 with ⟨hbt, _⟩ | hbeq
              · rw [hHbase_f] at hbt; exact Bool.noConfusion hbt
              · exact hbeq
            · -- Turned edge (`2*p.1 + p.2 < 0` and `3*Q ≤ p.1 + 2*p.2`)!
              have hp_cap : 3 * (Q : ℤ) ≤ p.1 + 2 * p.2 := by
                rcases hbent with h | h; exact (hp_hp h).elim; exact h
              have hd_bnd := knight_delta hd
              have hdx := abs_le.mp hd_bnd.1
              have hdy := abs_le.mp hd_bnd.2.1
              set pX : ℤ := p.1 + (Q : ℤ)
              set pY : ℤ := p.2 - 2 * (Q : ℤ)
              have hi_lo : 0 ≤ pX + 2 * pY := by unfold pX pY; omega
              have hi_hi : pX + 2 * pY ≤ 4 := by
                have hd1 := neg_le_abs d.1
                have hd2 := neg_le_abs d.2
                unfold pX pY; unfold q at hq_out2; simp only [Prod.fst_add, Prod.snd_add] at hq_out2; omega
              set i : ℕ := (pX + 2 * pY).toNat
              have hi4 : i ≤ 4 := by unfold i; omega
              have hiz : (i : ℤ) = pX + 2 * pY := by unfold i; omega
              have h2pXY : 2 * pX + pY < 0 := by unfold pX pY; omega
              have hpY_pos : 1 ≤ pY := by omega
              set n : ℕ := pY.toNat
              have hn1 : 1 ≤ n := by unfold n; omega
              have hnz : (n : ℤ) = pY := by unfold n; omega
              have hni : 2 * i < 3 * n := by omega
              have hpX_eq : pX = (i : ℤ) - 2 * (n : ℤ) := by omega
              set qX : ℤ := pX + d.1
              set qY : ℤ := pY + d.2
              have hq1_neg : ((i : ℤ) - 2 * (n : ℤ) + d.1) + 2 * ((n : ℤ) + d.2) < 0 := by
                unfold q at hq_out2; simp only [Prod.fst_add, Prod.snd_add] at hq_out2
                unfold pX at hiz hpX_eq; unfold pY at hiz hnz; omega
              have hq2_neg : 2 * ((i : ℤ) - 2 * (n : ℤ) + d.1) + ((n : ℤ) + d.2) < 0 := by
                unfold q at hq_out1; simp only [Prod.fst_add, Prod.snd_add] at hq_out1
                unfold pX at hiz hpX_eq; unfold pY at hiz hnz; omega
              have hZ_ge : -2 ≤ qY - qX := by unfold qX qY; omega
              -- Case: `16 + r < Q` -> `q ∉ D_{16+r}`!
              by_cases hltQ : 16 + r < Q
              · have hq_outD : ¬ inD (16 + r) q := by
                  intro hD
                  have h3 := hD.2.2
                  have h1 := neg_le_abs q.1; have h2 := le_abs_self q.2
                  unfold q at h1 h2 h3; simp only [Prod.fst_add, Prod.snd_add] at h1 h2 h3
                  unfold qX qY at hZ_ge; unfold pX pY at hZ_ge
                  omega
                have hb0 : (baseBH (16 + r)).1 q = false := by
                  cases hv : (baseBH (16 + r)).1 q with | false => rfl | true => exact (hq_outD (baseB_inD _ q hv)).elim
                have hc0 : (copyBH T (16 + r)).1 q = false := by
                  cases hv : (copyBH T (16 + r)).1 q with | false => rfl | true => exact (hq_outD (copyB_inD T _ q hv)).elim
                exact hb0.trans hc0.symm
              · -- `Q ≤ 16 + r < j`! Write `t := 16 + r - Q < j - Q`.
                set t : ℕ := 16 + r - Q
                have hQt : Q + t = 16 + r := by unfold t; omega
                have ht_le : t ≤ j - Q := by unfold t; omega
                set u : ℕ := (qY - qX + 8).toNat / 3
                have hu_def : u = (((((i : ℤ) - 2 * (n : ℤ), (n : ℤ)) + d).2 -
                    (((i : ℤ) - 2 * (n : ℤ), (n : ℤ)) + d).1 + 8).toNat / 3) := by
                  unfold u qX qY; simp only [Prod.fst_add, Prod.snd_add, hpX_eq, hnz]
                have htr := single_seed_transfer hm hj hkQ
                by_cases htu : t ≤ u
                · -- Lag of `q` at `Q + t` is `3 * t - (qY - qX) ≤ 8`!
                  by_cases hdq_neg : 3 * (t : ℤ) + qX - qY < 0
                  · have hq_outD : ¬ inD (16 + r) q := by
                      intro hD; have h3 := hD.2.2
                      have h1 := neg_le_abs q.1; have h2 := le_abs_self q.2
                      unfold q at h1 h2 h3; simp only [Prod.fst_add, Prod.snd_add] at h1 h2 h3
                      unfold qX qY at hdq_neg; unfold pX pY at hdq_neg
                      omega
                    have hb0 : (baseBH (16 + r)).1 q = false := by
                      cases hv : (baseBH (16 + r)).1 q with | false => rfl | true => exact (hq_outD (baseB_inD _ q hv)).elim
                    have hc0 : (copyBH T (16 + r)).1 q = false := by
                      cases hv : (copyBH T (16 + r)).1 q with | false => rfl | true => exact (hq_outD (copyB_inD T _ q hv)).elim
                    exact hb0.trans hc0.symm
                  · set dq : ℕ := (3 * (t : ℤ) + qX - qY).toNat
                    have hdq_z : (dq : ℤ) = 3 * (t : ℤ) + qX - qY := by unfold dq; omega
                    have hdq14 : dq ≤ 14 := by unfold u at htu; unfold dq; omega
                    have hhq_pos : 1 ≤ q.1 + q.2 := by
                      unfold q; simp only [Prod.fst_add, Prod.snd_add]
                      unfold pX at hpX_eq; unfold pY at hnz; omega
                    have htr_q := (htr t ht_le (q.1 + q.2) hhq_pos dq hdq14).1
                    rw [hQt] at htr_q
                    unfold baseStripB copyStripB at htr_q
                    have hallq : stripAllowed true (q.1 + q.2) = true := by
                      unfold stripAllowed; simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]; right; omega
                    have hparq : (q.1 + q.2 + (dq : ℤ) - 3 * ((16 + r : ℕ) : ℤ)) % 2 = 0 := by
                      unfold qX qY at hdq_z; unfold pX pY at hdq_z; unfold q; simp only [Prod.fst_add, Prod.snd_add]; omega
                    have hcellq : ((q.1 + q.2 + (dq : ℤ) - 3 * ((16 + r : ℕ) : ℤ)) / 2,
                        (q.1 + q.2 - (dq : ℤ) + 3 * ((16 + r : ℕ) : ℤ)) / 2) = q := by
                      apply Prod.ext <;> (unfold qX qY at hdq_z; unfold pX pY at hdq_z; unfold q; simp only [Prod.fst_add, Prod.snd_add]; omega)
                    simp only [show ¬(3 = 2) by decide, ↓reduceIte, hdq14, hallq, hparq, decide_true, Bool.true_and, hcellq] at htr_q
                    exact htr_q
                · -- `u + 1 ≤ t ≤ j - Q` -> apply `turned_edge_ok`!
                  have hu1_le : u + 1 ≤ j - Q := by omega
                  have hturn := turned_edge_ok hn1 hi4 hni hd hq1_neg hq2_neg
                  dsimp only at hturn
                  rw [← hu_def] at hturn
                  have hp_rel : ((i : ℤ) - 2 * (n : ℤ), (n : ℤ)) = (pX, pY) := Prod.ext hpX_eq.symm hnz
                  have hq_rel : (pX, pY) + d = (qX, qY) := rfl
                  rw [hp_rel, hq_rel] at hturn
                  rcases hturn with hssQ | hssP
                  · -- `q` is marked in `singleSeedStrip u` -> marked in BOTH `baseBH (Q + u)` and `copyBH T (Q + u)`!
                    unfold ss2DH at hssQ
                    by_cases hdq_ok : 0 ≤ 3 * (u : ℤ) + qX - qY ∧ 3 * (u : ℤ) + qX - qY ≤ 14
                    · simp only [hdq_ok, and_self, ↓reduceIte] at hssQ
                      set dq : ℕ := (3 * (u : ℤ) + qX - qY).toNat
                      have hdq_z : (dq : ℤ) = 3 * (u : ℤ) + qX - qY := by unfold dq; omega
                      have hdq14 : dq ≤ 14 := by unfold dq; omega
                      have hhq_pos : 1 ≤ q.1 + q.2 := by
                        unfold q; simp only [Prod.fst_add, Prod.snd_add]
                        unfold pX at hpX_eq; unfold pY at hnz; omega
                      have hhq_sub : q.1 + q.2 - (Q : ℤ) = qX + qY := by
                        unfold q qX qY pX pY; simp only [Prod.fst_add, Prod.snd_add]; ring
                      have htr_q := (htr u (by omega) (q.1 + q.2) hhq_pos dq hdq14).2 (by rwa [hhq_sub])
                      unfold baseStripH copyStripH at htr_q
                      have hallq : stripAllowed true (q.1 + q.2) = true := by
                        unfold stripAllowed; simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]; right; omega
                      have hparq : (q.1 + q.2 + (dq : ℤ) - 3 * ((4 ^ m + u : ℕ) : ℤ)) % 2 = 0 := by
                        unfold qX qY at hdq_z; unfold pX pY at hdq_z; unfold Q at hdq_z; unfold q
                        simp only [Prod.fst_add, Prod.snd_add]; push_cast at hdq_z ⊢; omega
                      have hcellq : ((q.1 + q.2 + (dq : ℤ) - 3 * ((4 ^ m + u : ℕ) : ℤ)) / 2,
                          (q.1 + q.2 - (dq : ℤ) + 3 * ((4 ^ m + u : ℕ) : ℤ)) / 2) = q := by
                        apply Prod.ext <;> (unfold qX qY at hdq_z; unfold pX pY at hdq_z; unfold Q at hdq_z; unfold q; simp only [Prod.fst_add, Prod.snd_add]; push_cast at hdq_z ⊢; omega)
                      simp only [show ¬(3 = 2) by decide, ↓reduceIte, hdq14, hallq, hparq, decide_true, Bool.true_and, hcellq] at htr_q
                      have hb0 : (baseBH (16 + r)).1 q = false :=
                        evolve_B_false_of_H originB originB (t := 4 ^ m + u) (u := 16 + r) (by omega) q htr_q.1
                      have hc0 : (copyBH T (16 + r)).1 q = false :=
                        evolve_B_false_of_H originB (fun x => (baseBH T).2 (x + (2 * (T : ℤ), (T : ℤ)))) (t := 4 ^ m + u) (u := 16 + r) (by omega) q htr_q.2
                      exact hb0.trans hc0.symm
                    · simp only [hdq_ok, ↓reduceIte] at hssQ; exact Bool.noConfusion hssQ
                  · -- `p` is marked in `singleSeedStrip (u + 1)` -> marked in `baseBH (Q + (u + 1))` -> contradicts `hHbase_f`!
                    unfold ss2DH at hssP
                    by_cases hdp_ok : 0 ≤ 3 * ((u + 1 : ℕ) : ℤ) + pX - pY ∧ 3 * ((u + 1 : ℕ) : ℤ) + pX - pY ≤ 14
                    · simp only [hdp_ok, and_self, ↓reduceIte] at hssP
                      set dp : ℕ := (3 * ((u + 1 : ℕ) : ℤ) + pX - pY).toNat
                      have hdp_z : (dp : ℤ) = 3 * ((u + 1 : ℕ) : ℤ) + pX - pY := by unfold dp; omega
                      have hdp14 : dp ≤ 14 := by unfold dp; omega
                      have hhp_pos : 1 ≤ p.1 + p.2 := by
                        unfold pX at hpX_eq; unfold pY at hnz; omega
                      have hhp_sub : p.1 + p.2 - (Q : ℤ) = pX + pY := by unfold pX pY; ring
                      have htr_p := (htr (u + 1) hu1_le (p.1 + p.2) hhp_pos dp hdp14).2 (by rwa [hhp_sub])
                      unfold baseStripH at htr_p
                      have hparp : (p.1 + p.2 + (dp : ℤ) - 3 * ((4 ^ m + (u + 1) : ℕ) : ℤ)) % 2 = 0 := by
                        unfold pX pY at hdp_z; unfold Q at hdp_z; push_cast at hdp_z ⊢; omega
                      have hcellp : ((p.1 + p.2 + (dp : ℤ) - 3 * ((4 ^ m + (u + 1) : ℕ) : ℤ)) / 2,
                          (p.1 + p.2 - (dp : ℤ) + 3 * ((4 ^ m + (u + 1) : ℕ) : ℤ)) / 2) = p := by
                        apply Prod.ext <;> (unfold pX pY at hdp_z; unfold Q at hdp_z; push_cast at hdp_z ⊢; omega)
                      simp only [show ¬(3 = 2) by decide, ↓reduceIte, hdp14, hparp, decide_true, Bool.true_and, hcellp] at htr_p
                      have hmono : (baseBH (16 + r)).2 p = true :=
                        evolve_H_mono originB originB (t := 4 ^ m + (u + 1)) (u := 16 + r) (by omega) p htr_p.1
                      rw [hHbase_f] at hmono; exact Bool.noConfusion hmono
                    · simp only [hdp_ok, ↓reduceIte] at hssP; exact Bool.noConfusion hssP
        have hcnt : hitCount (baseBH (16 + r)).1 p = hitCount (copyBH T (16 + r)).1 p := by
          unfold hitCount; congr 1; exact List.filter_congr hnbr
        have hany : knightList.any (fun d => (baseBH (16 + r)).1 (p + d)) =
            knightList.any (fun d => (copyBH T (16 + r)).1 (p + d)) := list_any_eq_of_mem hnbr
        refine ⟨?_, fun _ => ?_⟩
        · change (!((baseBH (16 + r)).2 p) && decide (hitCount (baseBH (16 + r)).1 p = 1)) =
            (!((copyBH T (16 + r)).2 p) && decide (hitCount (copyBH T (16 + r)).1 p = 1))
          rw [hcnt, hHp_eq]
        · change ((baseBH (16 + r)).2 p || knightList.any (fun d => (baseBH (16 + r)).1 (p + d))) =
            ((copyBH T (16 + r)).2 p || knightList.any (fun d => (copyBH T (16 + r)).1 (p + d)))
          rw [hany, hHp_eq]

end BentFinal

theorem OMA.solution : OMA.R_oeis_a322049_c2_R1.H2 := by
  intro m k j hm hj hkQ x y hmem hbent
  open BentCore BentBox BentExterior BentFinal in
  have hQ64 : 64 ≤ 4 ^ m := le_trans (by decide : 64 ≤ 4 ^ 3) (Nat.pow_le_pow_right (by decide) hm)
  have hk8 : 8 ≤ k := by
    have : 2 ^ 8 ≤ 2 ^ k := le_trans (by decide : 2 ^ 8 ≤ 256) (le_trans (by omega : 256 ≤ 4 * 4 ^ m) hkQ)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this
  have hj16 : 16 ≤ j := by omega
  have h3j_lt : 3 * j < 2 ^ k := by omega
  have hB_base : (baseBH j).1 (x, y) = true := (baseB_iff_new (t := j) (by omega) (x, y)).mpr hmem
  have hDj : inD j (x, y) := baseB_inD j (x, y) hB_base
  have hbent' : inBent (4 ^ m) (x, y) := by
    unfold inBent; dsimp only; push_cast; exact hbent
  have hB_copy : (copyBH (2 ^ k) j).1 (x, y) = true := by
    rw [← (bent_copy_eq hm hj hkQ j hj16 le_rfl (x, y) hDj hbent').1]
    exact hB_base
  have hne0 : (x, y) ≠ (0, 0) := by
    rintro h0; rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
    have h0H : (baseBH 0).2 (0, 0) = true := by decide
    have h0B : (baseBH j).1 (0, 0) = false := evolve_B_false_of_H originB originB (t := 0) (u := j) (by omega) (0, 0) h0H
    rw [h0B] at hB_base; exact Bool.noConfusion hB_base
  have hext : 0 < (x, y).1 ∨ 0 < (x, y).1 + (x, y).2 := by
    dsimp only
    rcases hbent' with h2xy | hcap
    · dsimp only at h2xy
      by_contra hnot
      push Not at hnot
      have hx0 : x = 0 := by omega
      have hy0 : y = 0 := by omega
      exact hne0 (Prod.ext hx0 hy0)
    · dsimp only at hcap
      have hy := abs_le.mp hDj.2.1; dsimp only at hy
      right; omega
  have hB_act := actual_eq_copy_exterior hk8 h3j_lt hDj hext
  rw [hB_copy] at hB_act
  have hpt : (x, y) + (2 * ((2 ^ k : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ)) = (2 * (2 : ℤ) ^ k + x, (2 : ℤ) ^ k + y) := by
    apply Prod.ext <;> (simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring)
  rw [hpt] at hB_act
  exact (baseB_iff_new (t := 2 ^ k + j) (by omega) _).mp hB_act

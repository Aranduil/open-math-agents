import OMAReductions.R_mo_226124_R2

-- Reduction mo-226124.R2.H2.R1 of step mo-226124.R2.H2
-- Credit: @MonMothma1ABY

/-!
After the opening, there are seven columns. For caps through height five,
a finite table gives concrete losing pairs of cuts. For two other pairs
we check a periodic strategy on a two-column strip with finite additions.
The remaining tests use only finite boards and boards with at most four
infinite columns.

For the latter tests, fix incomparable side cells d,e. Fill the rectangle
a ≤ d, b ≤ e in order of increasing coordinate sum. Cross out comparable
pairs, then pairs admitting a losing axial or incomparable third cut.
A third side cut leaving just one infinite column never gives a loss,
by many_sides. Mark each surviving pair unless a smaller pair in its row
or column is marked. H2 and H3 ask for a mark at (d,e) for some e whenever
the finite caps have not supplied a reply. The proof of table_wins shows
why this finite calculation suffices even without knowing the outcomes
of the single cuts.

The inner-column cases through height two include a periodic computation
on 111 shapes. For the outer cut (0,2,1) the periodic computation has
40 shapes. Both tables use ladder_period. A numerical lead for the
remaining (2,1,1) case is the axial response at height 19. This last
calculation is not used as a proof.
-/

namespace OMA.R_mo_226124_R2_H2_R1

open OMA.S_mo_226124

/-- Only incomparable replies in a finite board need to be tested. -/
def H1 : Prop :=
  let S := chomp Set.univ (1,2,0)
  ∀ n : ℕ, 5 < n →
    ∃ d ∈ chomp S (0,0,n), (d.1 ≠ 0 ∨ d.2.1 ≠ 0) ∧
      ∀ z ∈ chomp (chomp S (0,0,n)) d, ¬ z ≤ d →
        Wins (chomp (chomp (chomp S (0,0,n)) d) z)

/-- A cut in an inner column leaves only three infinite columns. If no
    finite cap already answers it, find a hit in the finite rectangle
    below (d,e). The predicates supplied to the table are on triple cuts. -/
def H2 : Prop :=
  let S := chomp Set.univ (1,2,0)
  ∀ d ∈ S, d.1.val + d.2.1.val = 1 → 3 ≤ d.2.2 → d ≠ (0,1,3) →
    (∀ n : ℕ, d.2.2 < n → Wins (chomp (chomp S d) (0,0,n))) →
    ∃ e ∈ S, (e.1 ≠ 0 ∨ e.2.1 ≠ 0) ∧ ¬ d ≤ e ∧
      ∀ M : Cell → Cell → Prop,
        (∀ a ≤ d, (a.1 ≠ 0 ∨ a.2.1 ≠ 0) → ∀ b ≤ e, (b.1 ≠ 0 ∨ b.2.1 ≠ 0) →
          (M a b ↔ (¬ a ≤ b ∧ ¬ b ≤ a) ∧
            (∀ z ∈ chomp (chomp S a) b, z ≠ (0,0,0) →
              ((z.1 = 0 ∧ z.2.1 = 0) ∨
                (¬ z ≤ a ∧ ¬ z ≤ b ∧
                  Set.Infinite {x ∈ chomp (chomp (chomp S a) b) z | x.1 ≠ 0 ∨ x.2.1 ≠ 0})) →
              Wins (chomp (chomp (chomp S a) b) z)) ∧
            (∀ u ∈ S, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) → u < a → ¬ M u b) ∧
            (∀ v ∈ S, (v.1 ≠ 0 ∨ v.2.1 ≠ 0) → v < b → ¬ M a v))) → M d e

/-- The outer columns. The third cut either caps the whole board or
    leaves at most four infinite columns. -/
def H3 : Prop :=
  let S := chomp Set.univ (1,2,0)
  ∀ d ∈ S, 2 ≤ d.1.val + d.2.1.val → (d = (2,1,1) ∨ 2 ≤ d.2.2) → d ≠ (1,1,2) →
    (∀ n : ℕ, d.2.2 < n → Wins (chomp (chomp S d) (0,0,n))) →
    ∃ e ∈ S, (e.1 ≠ 0 ∨ e.2.1 ≠ 0) ∧ ¬ d ≤ e ∧
      ∀ M : Cell → Cell → Prop,
        (∀ a ≤ d, (a.1 ≠ 0 ∨ a.2.1 ≠ 0) → ∀ b ≤ e, (b.1 ≠ 0 ∨ b.2.1 ≠ 0) →
          (M a b ↔ (¬ a ≤ b ∧ ¬ b ≤ a) ∧
            (∀ z ∈ chomp (chomp S a) b, z ≠ (0,0,0) →
              ((z.1 = 0 ∧ z.2.1 = 0) ∨
                (¬ z ≤ a ∧ ¬ z ≤ b ∧
                  Set.Infinite {x ∈ chomp (chomp (chomp S a) b) z | x.1 ≠ 0 ∨ x.2.1 ≠ 0})) →
              Wins (chomp (chomp (chomp S a) b) z)) ∧
            (∀ u ∈ S, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) → u < a → ¬ M u b) ∧
            (∀ v ∈ S, (v.1 ≠ 0 ∨ v.2.1 ≠ 0) → v < b → ¬ M a v))) → M d e

-- Credit for the following game lemmas: @Qwer2077.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/mo-226124.R1.lean#L23-L36 (via LTS Wiki)
lemma chomp_wf :
    WellFounded (fun T S : Set Cell => ∃ c ∈ S, T = chomp S c) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨s, hs⟩ => ?_⟩
  choose c hc he using hs
  have dec : Antitone s := by
    apply antitone_nat_of_succ_le
    intro n
    rw [he n]
    exact Set.sdiff_subset
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le c
  have hm : c j ∈ s (i + 1) := dec hij (hc j)
  rw [he i] at hm
  exact hm.2 hle

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/mo-226124.R1.lean#L39-L52 (via LTS Wiki)
lemma wins_iff (S : Set Cell) :
    Wins S ↔ ∃ c ∈ S, c ≠ (0, 0, 0) ∧ ¬ Wins (chomp S c) := by
  induction S using chomp_wf.induction with
  | h S ih =>
    constructor
    · rintro ⟨c, hc, hn, reply⟩
      refine ⟨c, hc, hn, fun hw => ?_⟩
      obtain ⟨d, hd, hd', hbad⟩ := (ih _ ⟨c, hc, rfl⟩).mp hw
      exact hbad (reply d hd hd')
    · rintro ⟨c, hc, hn, hlose⟩
      apply Wins.move c hc hn
      intro d hd hd'
      by_contra hbad
      exact hlose ((ih _ ⟨c, hc, rfl⟩).mpr ⟨d, hd, hd', hbad⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/mo-226124.R1.lean#L55-L59 (via LTS Wiki)
lemma absorb_bite (S : Set Cell) {c d : Cell} (h : d ≤ c) :
    chomp (chomp S c) d = chomp S d := by
  ext u
  change (u ∈ S ∧ ¬ c ≤ u) ∧ ¬ d ≤ u ↔ u ∈ S ∧ ¬ d ≤ u
  exact ⟨fun a => ⟨a.1.1, a.2⟩, fun a => ⟨⟨a.1, fun e => a.2 (h.trans e)⟩, a.2⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/mo-226124.R1.lean#L79-L83 (via LTS Wiki)
lemma bites_commute (S : Set Cell) (c d : Cell) :
    chomp (chomp S c) d = chomp (chomp S d) c := by
  ext u
  change (u ∈ S ∧ ¬ c ≤ u) ∧ ¬ d ≤ u ↔ (u ∈ S ∧ ¬ d ≤ u) ∧ ¬ c ≤ u
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/mo-226124.R1.lean#L86-L89 (via LTS Wiki)
lemma slice_mem {S : Set Cell} {c : Cell} {n : ℕ} :
    c ∈ chomp S (0, 0, n) ↔ c ∈ S ∧ c.2.2 < n := by
  change c ∈ S ∧ ¬ ((0 : Fin 3) ≤ c.1 ∧ (0 : Fin 3) ≤ c.2.1 ∧ n ≤ c.2.2) ↔ _
  simp

lemma replies_win {S : Set Cell} (hl : ¬ Wins S) {c : Cell} (hc : c ∈ S)
    (hn : c ≠ (0,0,0)) : Wins (chomp S c) := by
  by_contra h
  exact hl ((wins_iff S).mpr ⟨c,hc,hn,h⟩)

/-- A test for a win that requires checking only the replies incomparable with c.
    Any reply below c could have been made directly. -/
lemma transversal (S : Set Cell) (c : Cell) (hc : c ∈ S) (hn : c ≠ (0,0,0))
    (ht : ∀ z ∈ chomp S c, ¬ z ≤ c → Wins (chomp (chomp S c) z)) :
    Wins S := by
  by_contra h
  obtain ⟨z,hz,hne,hl⟩ := (wins_iff _).mp (replies_win h hc hn)
  by_cases he : z ≤ c
  · rw [absorb_bite S he] at hl
    exact hl (replies_win h hz.1 hne)
  · exact hl (ht z hz he)

lemma replace_left (S : Set Cell) (a b z : Cell) (h : z ≤ a) :
    chomp (chomp (chomp S a) b) z = chomp (chomp S z) b := by
  rw [bites_commute _ b z, absorb_bite S h]

lemma side_ne {z : Cell} (h : z.1 ≠ 0 ∨ z.2.1 ≠ 0) : z ≠ (0,0,0) := by
  rintro rfl
  simp at h

/-- The only inputs to the table for pairs are tests after an axial cut
    or a third cut incomparable with both indices. -/
lemma pair_rule (S : Set Cell) (a b : Cell)
    (lower : ∀ z ∈ S, z ≠ (0,0,0) → z ≤ a → z ≤ b → Wins (chomp S z)) :
    let M := fun u v : Cell => ¬ u ≤ v ∧ ¬ v ≤ u ∧ ¬ Wins (chomp (chomp S u) v)
    M a b ↔ (¬ a ≤ b ∧ ¬ b ≤ a) ∧
      (∀ z ∈ chomp (chomp S a) b, z ≠ (0,0,0) →
        ((z.1 = 0 ∧ z.2.1 = 0) ∨ (¬ z ≤ a ∧ ¬ z ≤ b)) →
        Wins (chomp (chomp (chomp S a) b) z)) ∧
      (∀ u ∈ S, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) → u < a → ¬ M u b) ∧
      (∀ v ∈ S, (v.1 ≠ 0 ∨ v.2.1 ≠ 0) → v < b → ¬ M a v) := by
  dsimp only
  constructor
  · rintro ⟨hab,hba,hl⟩
    refine ⟨⟨hab,hba⟩, fun z hz hn _ => replies_win hl hz hn, ?_, ?_⟩
    · rintro u hu hs hlt ⟨_,hbu,hlose⟩
      have ht := replies_win hl (c := u) ⟨⟨hu,not_le_of_gt hlt⟩,hbu⟩ (side_ne hs)
      rw [replace_left S a b u hlt.le] at ht
      exact hlose ht
    · rintro v hv hs hlt ⟨hav,_,hlose⟩
      have ht := replies_win hl (c := v) ⟨⟨hv,hav⟩,not_le_of_gt hlt⟩ (side_ne hs)
      rw [absorb_bite _ hlt.le] at ht
      exact hlose ht
  · rintro ⟨⟨hab,hba⟩,ht,hleft,hright⟩
    refine ⟨hab,hba,fun hw => ?_⟩
    obtain ⟨z,hz,hn,hl⟩ := (wins_iff _).mp hw
    change (z ∈ S ∧ ¬ a ≤ z) ∧ ¬ b ≤ z at hz
    by_cases h0 : z.1 = 0 ∧ z.2.1 = 0
    · exact hl (ht z hz hn (.inl h0))
    have hs : z.1 ≠ 0 ∨ z.2.1 ≠ 0 := by tauto
    by_cases ha : z ≤ a
    · rw [replace_left S a b z ha] at hl
      by_cases hb : z ≤ b
      · rw [bites_commute S z b, absorb_bite S hb] at hl
        exact hl (lower z hz.1.1 hn ha hb)
      · exact hleft z hz.1.1 hs (lt_of_le_not_ge ha hz.1.2) ⟨hb,hz.2,hl⟩
    · by_cases hb : z ≤ b
      · rw [absorb_bite _ hb] at hl
        exact hright z hz.1.1 hs (lt_of_le_not_ge hb hz.2) ⟨hz.1.2,ha,hl⟩
      · exact hl (ht z hz hn (.inr ⟨ha,hb⟩))

lemma cap_unique (S : Set Cell) (a b : ℕ) (ha : 0 < a) (hb : a < b) (h : (0,0,a) ∈ S)
    (hl : ¬ Wins (chomp S (0,0,a))) : Wins (chomp S (0,0,b)) := by
  apply (wins_iff _).2
  refine ⟨(0,0,a), slice_mem.mpr ⟨h,hb⟩, by simp [ha.ne'], ?_⟩
  rwa [absorb_bite _ (show ((0,0,a) : Cell) ≤ (0,0,b) from ⟨le_rfl,le_rfl,hb.le⟩)]

lemma side_residual (S : Set Cell)
    (h : ∀ n : ℕ, 0 < n → (0,0,n) ∈ S → Wins (chomp S (0,0,n)))
    (hw : Wins S) :
    ∃ c ∈ S, (c.1 ≠ 0 ∨ c.2.1 ≠ 0) ∧ ¬ Wins (chomp S c) := by
  obtain ⟨⟨i,j,k⟩,hc,hn,hl⟩ := (wins_iff S).mp hw
  refine ⟨(i,j,k),hc,?_,hl⟩
  by_contra! e
  change i = 0 ∧ j = 0 at e
  obtain ⟨rfl,rfl⟩ := e
  exact hl (h k (by simp at hn; omega) hc)

lemma keep_axis {S : Set Cell} (ax : ∀ n : ℕ, (0,0,n) ∈ S)
    {d : Cell} (h : d.1 ≠ 0 ∨ d.2.1 ≠ 0) (n : ℕ) :
    (0,0,n) ∈ chomp S d := by
  refine ⟨ax n, fun he => ?_⟩
  rcases h with h | h
  · exact h (le_antisymm he.1 (Fin.zero_le _))
  · exact h (le_antisymm he.2.1 (Fin.zero_le _))

/-- On a losing board with an infinite axis, distinct positive cap heights
    require distinct side replies. In particular finite side sets never suffice. -/
lemma many_sides {S : Set Cell} (ax : ∀ n : ℕ, (0,0,n) ∈ S) (hl : ¬ Wins S) :
    Set.Infinite {x ∈ S | x.1 ≠ 0 ∨ x.2.1 ≠ 0} := by
  have h (n : ℕ) : ∃ d ∈ S, (d.1 ≠ 0 ∨ d.2.1 ≠ 0) ∧
      ¬ Wins (chomp (chomp S d) (0,0,n+1)) := by
    have hn : ((0,0,n+1) : Cell) ≠ (0,0,0) := by simp
    have hw := replies_win hl (ax (n+1)) hn
    obtain ⟨d,hd,hs,hdw⟩ := side_residual _ (by
      intro m hm hmem
      have hm' : m < n+1 := (slice_mem.mp hmem).2
      rw [absorb_bite S (show ((0,0,m) : Cell) ≤ (0,0,n+1) from
        ⟨le_rfl,le_rfl,hm'.le⟩)]
      exact replies_win hl (ax m) (by simp [hm.ne'])) hw
    rw [bites_commute] at hdw
    exact ⟨d,hd.1,hs,hdw⟩
  choose f hmem hs hf using h
  have no (i j : ℕ) (he : f i = f j) (hlt : i < j) : False := by
    have hj := hf j
    rw [← he] at hj
    exact hj (cap_unique (chomp S (f i)) (i+1) (j+1) (Nat.succ_pos _)
      (Nat.succ_lt_succ hlt) (keep_axis ax (hs i) _) (hf i))
  have hi : Function.Injective f := by
    intro i j he
    exact le_antisymm (le_of_not_gt (no j i he.symm)) (le_of_not_gt (no i j he))
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨i,rfl⟩
  exact ⟨hmem i,hs i⟩

/-- If d lost, actual losing pairs on the finite rectangle below (d,e)
    would satisfy this table. Its final entry would contradict that loss. -/
lemma table_wins {S : Set Cell} (ax : ∀ n : ℕ, (0,0,n) ∈ S)
    {d : Cell} (hd : d.1 ≠ 0 ∨ d.2.1 ≠ 0)
    (certificate : ∃ e ∈ S, (e.1 ≠ 0 ∨ e.2.1 ≠ 0) ∧ ¬ d ≤ e ∧
      ∀ M : Cell → Cell → Prop,
        (∀ a ≤ d, (a.1 ≠ 0 ∨ a.2.1 ≠ 0) → ∀ b ≤ e, (b.1 ≠ 0 ∨ b.2.1 ≠ 0) →
          (M a b ↔ (¬ a ≤ b ∧ ¬ b ≤ a) ∧
            (∀ z ∈ chomp (chomp S a) b, z ≠ (0,0,0) →
              ((z.1 = 0 ∧ z.2.1 = 0) ∨
                (¬ z ≤ a ∧ ¬ z ≤ b ∧
                  Set.Infinite {x ∈ chomp (chomp (chomp S a) b) z | x.1 ≠ 0 ∨ x.2.1 ≠ 0})) →
              Wins (chomp (chomp (chomp S a) b) z)) ∧
            (∀ u ∈ S, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) → u < a → ¬ M u b) ∧
            (∀ v ∈ S, (v.1 ≠ 0 ∨ v.2.1 ≠ 0) → v < b → ¬ M a v))) → M d e) :
    Wins (chomp S d) := by
  by_contra h
  obtain ⟨e,he,hs,hde,cert⟩ := certificate
  let M := fun u v : Cell => ¬ u ≤ v ∧ ¬ v ≤ u ∧ ¬ Wins (chomp (chomp S u) v)
  suffices hit : M d e from hit.2.2 (replies_win h ⟨he,hde⟩ (side_ne hs))
  apply cert
  intro a ha sa b hb sb
  have low (z : Cell) (hz : z ∈ S) (hn : z ≠ (0,0,0)) (hza : z ≤ a) (hzb : z ≤ b) :
      Wins (chomp S z) := by
    have keep : z ∈ chomp S d := ⟨hz,fun hdz => hde ((show d ≤ z from hdz).trans (hzb.trans hb))⟩
    rw [← absorb_bite S (hza.trans ha)]
    exact replies_win h keep hn
  rw [show M a b ↔ _ from pair_rule S a b low]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  constructor
  · intro ht z hz hn hcase
    exact ht z hz hn (hcase.imp_right (fun hz' => ⟨hz'.1,hz'.2.1⟩))
  · intro ht z hz hn hcase
    rcases hcase with h0 | ⟨hza,hzb⟩
    · exact ht z hz hn (.inl h0)
    by_cases h0 : z.1 = 0 ∧ z.2.1 = 0
    · exact ht z hz hn (.inl h0)
    have sz : z.1 ≠ 0 ∨ z.2.1 ≠ 0 := by tauto
    by_contra hl
    have hi := many_sides (keep_axis (keep_axis (keep_axis ax sa) sb) sz) hl
    exact hl (ht z hz hn (.inr ⟨hza,hzb,hi⟩))

/-- Each row gives a finite board and, for every non-poison cut, a reply
    and its destination row. The board masks omit the poison cell. -/
lemma finite_table (N R : ℕ) (cell : ℕ → Cell) (keep mask : ℕ → ℕ)
    (reply dest : ℕ → ℕ → ℕ)
    (hn : ∀ i < N, cell i ≠ (0,0,0))
    (hc : ∀ i < N, ∀ j < N, (keep i).testBit j = true ↔ ¬ cell i ≤ cell j)
    (hcheck : (List.range R).all (fun r => (List.range N).all (fun i =>
      !(mask r).testBit i || (let j := reply r i
                              let t := dest r i
                              decide (j < N) && decide (t < R) &&
                                (mask r &&& keep i).testBit j &&
                                decide (mask r &&& keep i &&& keep j = mask t)))) = true) :
    ∀ r < R, ¬ Wins (insert (0,0,0) {c : Cell | ∃ i < N,
      (mask r).testBit i = true ∧ cell i = c}) := by
  let board := fun m : ℕ => insert ((0,0,0) : Cell) {c : Cell | ∃ i < N,
    m.testBit i = true ∧ cell i = c}
  have cut (m i : ℕ) (hi : i < N) : chomp (board m) (cell i) = board (m &&& keep i) := by
    ext c
    change ((c = (0,0,0) ∨ ∃ j < N, m.testBit j = true ∧ cell j = c) ∧ ¬ cell i ≤ c) ↔
      (c = (0,0,0) ∨ ∃ j < N, (m &&& keep i).testBit j = true ∧ cell j = c)
    have hp : ¬ cell i ≤ ((0,0,0) : Cell) := by
      intro h
      exact hn i hi (le_antisymm h ⟨Fin.zero_le _, Fin.zero_le _, Nat.zero_le _⟩)
    constructor
    · rintro ⟨rfl | ⟨j,hj,hm,rfl⟩,hc'⟩
      · exact .inl rfl
      · exact .inr ⟨j,hj,by rw [Nat.testBit_and, Bool.and_eq_true]; exact ⟨hm,(hc i hi j hj).mpr hc'⟩,rfl⟩
    · rintro (rfl | ⟨j,hj,hm,rfl⟩)
      · exact ⟨.inl rfl,hp⟩
      · rw [Nat.testBit_and, Bool.and_eq_true] at hm
        exact ⟨.inr ⟨j,hj,hm.1,rfl⟩,(hc i hi j hj).mp hm.2⟩
  suffices aux : ∀ S, Wins S → ∀ r < R, S ≠ board (mask r) by
    exact fun r hr hw => aux _ hw r hr rfl
  intro S hw
  induction hw with
  | @move S c hc' hne _ ih =>
    intro r hr eq
    subst S
    rcases hc' with he | ⟨i,hi,hm,rfl⟩
    · exact hne he
    have chk := List.all_eq_true.mp (List.all_eq_true.mp hcheck r (List.mem_range.mpr hr))
      i (List.mem_range.mpr hi)
    simp only [hm, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at chk
    obtain ⟨⟨⟨hj,ht⟩,hb⟩,step⟩ := chk
    have here : cell (reply r i) ∈ chomp (board (mask r)) (cell i) := by
      rw [cut _ _ hi]
      exact Or.inr ⟨_,hj,hb,rfl⟩
    apply ih _ here (hn _ hj) _ ht
    rw [cut _ _ hi, cut _ _ hj, step]

/-- The first unblocked height is the unique losing cap height. -/
lemma cap_choice {S : Set Cell} (ax : ∀ n : ℕ, (0,0,n) ∈ S)
    (n g : ℕ) (pos : 0 < n+g)
    (previous : ∀ k < n, 0 < k → Wins (chomp S (0,0,k)))
    (free : ¬ ∃ d ∈ chomp S (0,0,n+g), (d.1 ≠ 0 ∨ d.2.1 ≠ 0) ∧
      ¬ Wins (chomp (chomp S (0,0,n+g)) d))
    (occ : ∀ v < g, 0 < n+v → ∃ d ∈ chomp S (0,0,n+v),
      (d.1 ≠ 0 ∨ d.2.1 ≠ 0) ∧ ¬ Wins (chomp (chomp S (0,0,n+v)) d)) :
    ∀ v : ℕ, 0 < n+v → (¬ Wins (chomp S (0,0,n+v)) ↔ v = g) := by
  have small (k : ℕ) (hk : k < n+g) (hp : 0 < k) : Wins (chomp S (0,0,k)) := by
    by_cases h : k < n
    · exact previous k h hp
    obtain ⟨d,hd,hs,hl⟩ := occ (k-n) (by omega) (by omega)
    rw [Nat.add_sub_of_le (by omega : n ≤ k)] at hd hl
    exact (wins_iff _).mpr ⟨d,hd,side_ne hs,hl⟩
  have lose : ¬ Wins (chomp S (0,0,n+g)) := by
    intro hw
    apply free
    apply side_residual _ _ hw
    intro k hk hm
    have hlt : k < n+g := (slice_mem.mp hm).2
    rw [absorb_bite S (show ((0,0,k) : Cell) ≤ (0,0,n+g) from ⟨le_rfl,le_rfl,hlt.le⟩)]
    exact small k hlt hk
  intro v hv
  refine ⟨fun hl => ?_,fun he => he.symm ▸ lose⟩
  rcases lt_trichotomy v g with h|h|h
  · exact (hl (small _ (by omega) hv)).elim
  · exact h
  · exact (hl (cap_unique S _ _ pos (by omega) (ax _) lose)).elim

lemma side_chomp_mem {S : Set Cell} {d : Cell} {n : ℕ} :
    d ∈ chomp S (0,1,n) ↔ d ∈ S ∧ (d.2.1 = 0 ∨ d.2.2 < n) := by
  change d ∈ S ∧ ¬ ((0:Fin 3) ≤ d.1 ∧ (1:Fin 3) ≤ d.2.1 ∧ n ≤ d.2.2) ↔ _
  exact and_congr Iff.rfl (by omega)

lemma early_cap (S : Set Cell) {k n : ℕ} (h : k ≤ n) :
    chomp (chomp S (0,1,n)) (0,0,k) = chomp S (0,0,k) :=
  absorb_bite S ⟨le_rfl, Fin.zero_le _,h⟩

/-- A pair of infinite columns plus finitely many other cells. Cutting the
    second column to n, the value F i n is one plus the offset of the first
    losing axial height ≥ n, or zero if a smaller height already loses.
    Q records the heights blocked by earlier cuts in the second column. -/
lemma ladder (R : ℕ) (S : ℕ → Set Cell) (E : ℕ → List (Cell × ℕ))
    (mem : ∀ i < R, ∀ c : Cell, c ∈ S i ↔ (c.1 = 0 ∧ c.2.1 ≤ 1) ∨ ∃ j, (c,j) ∈ E i)
    (edges : ∀ i < R, ∀ p ∈ E i, p.2 < i ∧ (p.1.1 ≠ 0 ∨ 1 < p.1.2.1) ∧
      chomp (S i) p.1 = S p.2)
    (F : ℕ → ℕ → ℕ) (Q : ℕ → ℕ → ℕ → Prop)
    (init : ∀ i < R, F i 0 ≠ 0 ∧ ∀ v, ¬ Q i 0 v)
    (next : ∀ i < R, ∀ n, (F i (n+1) ≠ 0 ↔ 1 < F i n) ∧
      ∀ v, Q i (n+1) v ↔ Q i n (v+1) ∨ F i n = v+2)
    (mex : let blocked := fun i n v : ℕ => Q i n v ∨ ∃ p ∈ E i,
      p.1.2.2 < n+v ∧ (p.1.2.1 = 0 ∨ p.1.2.2 < n) ∧ F p.2 n = v+1
           ∀ i < R, ∀ n, F i n ≠ 0 →
            let g := F i n - 1
            0 < n+g ∧ ¬ blocked i n g ∧ ∀ v < g, 0 < n+v → blocked i n v) :
    ∀ n, ∀ i < R, ∀ v, 0 < n+v →
      (¬ Wins (chomp (chomp (S i) (0,1,n)) (0,0,n+v)) ↔ F i n = v+1) := by
  let B := fun i n a : ℕ => chomp (chomp (S i) (0,1,n)) (0,0,a)
  let invariant := fun n : ℕ => ∀ i < R,
    (F i n ≠ 0 ↔ ∀ k < n, 0 < k → Wins (chomp (S i) (0,0,k))) ∧
    ∀ v, Q i n v ↔ ∃ j < n, ¬ Wins (B i j (n+v))
  let valid := fun n : ℕ => ∀ i < R, ∀ v, 0 < n+v → (¬ Wins (B i n (n+v)) ↔ F i n = v+1)
  let blocked := fun i n v : ℕ => Q i n v ∨ ∃ p ∈ E i,
      p.1.2.2 < n+v ∧ (p.1.2.1 = 0 ∨ p.1.2.2 < n) ∧ F p.2 n = v+1
  have axis (i : ℕ) (hi : i < R) (n : ℕ) (k : ℕ) : (0,0,k) ∈ chomp (S i) (0,1,n) :=
    side_chomp_mem.mpr ⟨(mem i hi _).mpr (.inl ⟨rfl,Fin.zero_le _⟩),.inl rfl⟩
  have sound (n : ℕ) (inv : invariant n) : valid n := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have hit (v : ℕ) (hv : 0 < n+v) :
          (∃ d ∈ B i n (n+v), (d.1 ≠ 0 ∨ d.2.1 ≠ 0) ∧
             ¬ Wins (chomp (B i n (n+v)) d)) ↔ blocked i n v := by
        constructor
        · rintro ⟨d,hd,hs,hl⟩
          obtain ⟨hd',hlt⟩ := slice_mem.mp hd
          obtain ⟨hd'',keep⟩ := side_chomp_mem.mp hd'
          dsimp only [B] at hl
          rw [bites_commute _ _ d, bites_commute _ _ d] at hl
          rcases (mem i hi d).mp hd'' with ⟨h0,h1⟩|⟨j,hj⟩
          · have h1' : d.2.1 = 1 := by omega
            have h := (show d = (0,1,d.2.2) from Prod.ext h0 (Prod.ext h1' rfl))
            have hlt' : d.2.2 < n := by omega
            have key : d ≤ ((0,1,n) : Cell) := ⟨h0.le,h1,hlt'.le⟩
            rw [bites_commute (S i) d (0,1,n),absorb_bite (S i) key] at hl
            left
            apply ((inv i hi).2 v).mpr
            refine ⟨d.2.2,hlt',?_⟩
            change ¬ Wins (chomp (chomp (S i) (0,1,d.2.2)) (0,0,n+v))
            rwa [← h]
          · obtain ⟨lt,_,he⟩ := edges i hi (d,j) hj
            change j < i at lt
            change chomp (S i) d = S j at he
            rw [he] at hl
            exact .inr ⟨(d,j),hj,hlt,keep,(ih j lt (lt.trans hi) v hv).mp hl⟩
        · rintro (hq|⟨⟨d,j⟩,hj,hlt,hkeep,he⟩)
          · obtain ⟨j,hj,hl⟩ := ((inv i hi).2 v).mp hq
            refine ⟨(0,1,j),slice_mem.mpr ⟨side_chomp_mem.mpr ⟨?_,.inr hj⟩,?_⟩,
              .inr (show (1:Fin 3) ≠ 0 by decide),?_⟩
            · exact (mem i hi _).mpr (.inl ⟨rfl,le_rfl⟩)
            · change j < n+v
              omega
            · dsimp only [B]
              rw [bites_commute _ (0,0,n+v) (0,1,j), absorb_bite (S i)
                (show ((0,1,j) : Cell) ≤ (0,1,n) from ⟨le_rfl,le_rfl,hj.le⟩)]
              exact hl
          · obtain ⟨lt,hs,hcut⟩ := edges i hi (d,j) hj
            change j < i at lt
            change d.1 ≠ 0 ∨ 1 < d.2.1 at hs
            change chomp (S i) d = S j at hcut
            refine ⟨d,slice_mem.mpr ⟨side_chomp_mem.mpr ⟨(mem i hi d).mpr (.inr ⟨j,hj⟩),
              hkeep⟩,hlt⟩,by omega,?_⟩
            dsimp only [B]
            rw [bites_commute _ _ d,bites_commute _ _ d,hcut]
            exact (ih j lt (lt.trans hi) v hv).mpr he
      by_cases h : F i n = 0
      · intro v hv
        have hn := mt (inv i hi).1.mpr (not_not.mpr h)
        push Not at hn
        obtain ⟨k,hk,hp,hl⟩ := hn
        rw [← early_cap (S i) hk.le] at hl
        have hw := cap_unique _ k (n+v) hp (by omega) (axis i hi n k) hl
        change ¬ Wins (chomp (chomp (S i) (0,1,n)) (0,0,n+v)) ↔ _
        simp [hw,h]
      · obtain ⟨hp,free,occ⟩ := mex i hi n h
        have hw (k : ℕ) (hk : k < n) (hk' : 0 < k) :
            Wins (chomp (chomp (S i) (0,1,n)) (0,0,k)) := by
          rw [early_cap _ hk.le]
          exact (inv i hi).1.mp h k hk hk'
        have hcap := cap_choice (axis i hi n) n (F i n-1) hp hw
          (mt (hit _ hp).mp free) (fun v hv hpv => (hit v hpv).mpr (occ v hv hpv))
        intro v hv
        exact (hcap v hv).trans (by omega)
  have ind : ∀ n, invariant n := by
    intro n
    induction n with
    | zero =>
      intro i hi
      exact ⟨iff_of_true (init i hi).1 (by simp),fun v =>
        iff_of_false ((init i hi).2 v) (by simp)⟩
    | succ n inv =>
      have hn := sound n inv
      intro i hi
      constructor
      · rw [(next i hi n).1]
        have step : F i n ≠ 1 ↔ (0 < n → Wins (chomp (S i) (0,0,n))) := by
          by_cases hn0 : n = 0
          · subst n
            have pos := (mex i hi 0 (init i hi).1).1
            exact iff_of_true (by omega) (by simp)
          · have hh := hn i hi 0 (by omega)
            dsimp only [B,Nat.add_zero] at hh
            rw [early_cap _ le_rfl] at hh
            simp [show 0 < n by omega,← hh]
        constructor
        · intro h k hk hp
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt|rfl
          · exact (inv i hi).1.mp (by omega) k hlt hp
          · exact step.mp (by omega) hp
        · intro h
          have h1 := (inv i hi).1.mpr fun k hk => h k (by omega)
          have h2 := step.mpr (h n (by omega))
          omega
      · intro v
        rw [(next i hi n).2, (inv i hi).2, show n+1+v = n+(v+1) by omega]
        have aux := hn i hi (v+1) (by omega)
        constructor
        · rintro (⟨j,hj,h⟩|h)
          · exact ⟨j,by omega,h⟩
          · exact ⟨n,by omega,aux.mpr h⟩
        · rintro ⟨j,hj,h⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|rfl
          · exact .inl ⟨j,hlt,h⟩
          · exact .inr (aux.mp h)
  exact fun n => sound n (ind n)

lemma ladder_end (R : ℕ) (S : ℕ → Set Cell) (E : ℕ → List (Cell × ℕ))
    (mem : ∀ i < R, ∀ c : Cell, c ∈ S i ↔ (c.1 = 0 ∧ c.2.1 ≤ 1) ∨ ∃ j, (c,j) ∈ E i)
    (edges : ∀ i < R, ∀ p ∈ E i, p.2 < i ∧ (p.1.1 ≠ 0 ∨ 1 < p.1.2.1) ∧
      chomp (S i) p.1 = S p.2)
    (i : ℕ) (hi : i < R) :
    ¬ Wins (S i) ↔ (∀ n : ℕ, 0 < n → Wins (chomp (S i) (0,0,n))) ∧
      ∀ p ∈ E i, Wins (S p.2) := by
  constructor
  · intro hl
    constructor
    · exact fun n hn => replies_win hl ((mem i hi _).mpr (.inl ⟨rfl,Fin.zero_le _⟩))
        (by simp [hn.ne'])
    · intro p hp
      obtain ⟨_,hs,he⟩ := edges i hi p hp
      rw [← he]
      exact replies_win hl ((mem i hi _).mpr (.inr ⟨p.2,hp⟩)) (side_ne (by omega))
  · rintro ⟨ax,extra⟩ hw
    obtain ⟨d,hd,hs,hl⟩ := side_residual _ (fun n hn _ => ax n hn) hw
    rcases (mem i hi d).mp hd with ⟨hd0,hd1⟩|⟨j,hj⟩
    · have hb : d.2.1 = 1 := by omega
      have eq : d = (0,1,d.2.2) := Prod.ext hd0 (Prod.ext hb rfl)
      have inf := many_sides (keep_axis (S := S i) (fun n =>
        (mem i hi _).mpr (.inl ⟨rfl,Fin.zero_le _⟩)) hs) hl
      apply inf
      refine ((Set.finite_range (fun j : Fin d.2.2 => ((0,1,j.val) : Cell))).union
        (((E i).map Prod.fst).toFinset.finite_toSet)).subset ?_
      rintro c ⟨hc,hc'⟩
      rw [eq] at hc
      obtain ⟨hc,hk⟩ := side_chomp_mem.mp hc
      rcases (mem i hi c).mp hc with ⟨h0,h1⟩|⟨j,hj⟩
      · left
        exact ⟨⟨c.2.2,by omega⟩,Prod.ext h0.symm (Prod.ext (by change (1:Fin 3) = c.2.1; omega) rfl)⟩
      · right
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(c,j),hj,rfl⟩)
    · apply hl
      rw [show chomp (S i) d = S j from (edges i hi (d,j) hj).2.2]
      exact extra (d,j) hj

lemma ladder_edges (R : ℕ) (E : ℕ → List (Cell × ℕ))
    (check : ∀ i < R, ∀ p ∈ E i,
      p.2 < i ∧ (p.1.1 ≠ 0 ∨ 1 < p.1.2.1) ∧
      (∀ q ∈ E i, ¬ p.1 ≤ q.1 → q.1 ∈ (E p.2).map Prod.fst) ∧
      (∀ u ∈ E p.2, ¬ p.1 ≤ u.1 ∧ u.1 ∈ (E i).map Prod.fst)) :
    let S := fun i => {c : Cell | (c.1 = 0 ∧ c.2.1 ≤ 1) ∨ ∃ j, (c,j) ∈ E i}
    ∀ i < R, ∀ p ∈ E i, p.2 < i ∧ (p.1.1 ≠ 0 ∨ 1 < p.1.2.1) ∧
      chomp (S i) p.1 = S p.2 := by
  intro S i hi p hp
  obtain ⟨hlt,hs,left,right⟩ := check i hi p hp
  refine ⟨hlt,hs,?_⟩
  ext c
  change (((c.1 = 0 ∧ c.2.1 ≤ 1) ∨ ∃ j, (c,j) ∈ E i) ∧ ¬ p.1 ≤ c) ↔ _
  constructor
  · rintro ⟨h|⟨j,hj⟩,keep⟩
    · exact Or.inl h
    · obtain ⟨⟨u,t⟩,hu,he⟩ := List.mem_map.mp (left (c,j) hj keep)
      change u = c at he
      subst u
      exact Or.inr ⟨t,hu⟩
  · rintro (h|⟨j,hj⟩)
    · refine ⟨Or.inl h, fun he => ?_⟩
      have h1 := he.1
      have h2 := he.2.1
      omega
    · obtain ⟨keep,hm⟩ := right (c,j) hj
      obtain ⟨⟨u,t⟩,hu,he⟩ := List.mem_map.mp hm
      change u = c at he
      subst u
      exact ⟨Or.inr ⟨t,hu⟩,keep⟩

/-- A finite sequence of states, followed by a cycle. The index map t must
    preserve all height comparisons involving the finite cells. -/
lemma ladder_period (R T D H : ℕ) (S : ℕ → Set Cell) (E : ℕ → List (Cell × ℕ))
    (mem : ∀ i < R, ∀ c : Cell, c ∈ S i ↔ (c.1 = 0 ∧ c.2.1 ≤ 1) ∨ ∃ j, (c,j) ∈ E i)
    (edges : ∀ i < R, ∀ p ∈ E i, p.2 < i ∧ (p.1.1 ≠ 0 ∨ 1 < p.1.2.1) ∧
      chomp (S i) p.1 = S p.2)
    (height : ∀ i < R, ∀ p ∈ E i, p.1.2.2 < H)
    (t jump : ℕ → ℕ) (tz : t 0 = 0)
    (time : ∀ n, t n < T ∧ t (n+1) = jump (t n) ∧
      (t n = n ∨ (H ≤ t n ∧ H ≤ n ∧ 0 < t n ∧ 0 < n)))
    (covers : ∀ k < T, t k = k)
    (F Q : ℕ → ℕ → ℕ) (P : ℕ → Bool)
    (start : ∀ i < R, F i 0 ≠ 0 ∧ Q i 0 = 0)
    (trans : ∀ i < R, ∀ k < T, F i k ≤ D+1 ∧
      (F i (jump k) ≠ 0 ↔ 1 < F i k) ∧
      ∀ v < D, ((Q i (jump k)).testBit v = true ↔
        (v+1 < D ∧ (Q i k).testBit (v+1) = true) ∨ F i k = v+2))
    (mex : let blocked := fun i k v : ℕ =>
             (v < D ∧ (Q i k).testBit v = true) ∨ (E i).any (fun p => decide
              (p.1.2.2 < k+v ∧ (p.1.2.1 = 0 ∨ p.1.2.2 < k) ∧ F p.2 k = v+1)) = true
           ∀ i < R, ∀ k < T, F i k ≠ 0 →
             let g := F i k - 1
             0 < k+g ∧ ¬ blocked i k g ∧ ∀ v < g, 0 < k+v → blocked i k v)
    (final : ∀ i < R, (P i = true ↔
       (∀ k < T, F i k ≠ 1) ∧ ∀ p ∈ E i, P p.2 ≠ true)) :
    ∀ i < R, ¬ Wins (S i) ↔ P i = true := by
  simp only [List.any_eq_true, decide_eq_true_eq] at mex
  let f := fun i n => F i (t n)
  let q := fun i n v => v < D ∧ (Q i (t n)).testBit v = true
  have init (i : ℕ) (hi : i < R) : f i 0 ≠ 0 ∧ ∀ v, ¬ q i 0 v := by
    obtain ⟨hf,hq⟩ := start i hi
    simp [f,q,tz,hf,hq]
  have next (i : ℕ) (hi : i < R) (n : ℕ) : (f i (n+1) ≠ 0 ↔ 1 < f i n) ∧
      ∀ v, q i (n+1) v ↔ q i n (v+1) ∨ f i n = v+2 := by
    obtain ⟨ht,hj,_⟩ := time n
    obtain ⟨hb,hne,step⟩ := trans i hi _ ht
    dsimp only [f,q]
    rw [hj]
    refine ⟨hne,fun v => ?_⟩
    by_cases hv : v < D
    · rw [and_iff_right hv]
      exact step v hv
    · simp [hv,show ¬ v+1 < D by omega,show F i (t n) ≠ v+2 by omega]
  have rule : let blocked := fun i n v : ℕ => q i n v ∨ ∃ p ∈ E i,
                p.1.2.2 < n+v ∧ (p.1.2.1 = 0 ∨ p.1.2.2 < n) ∧ f p.2 n = v+1
              ∀ i < R, ∀ n, f i n ≠ 0 →
                let g := f i n - 1
                0 < n+g ∧ ¬ blocked i n g ∧ ∀ v < g, 0 < n+v → blocked i n v := by
    intro blocked i hi n h
    obtain ⟨ht,_,hs⟩ := time n
    have same (v : ℕ) : blocked i n v ↔
        ((v < D ∧ (Q i (t n)).testBit v = true) ∨ ∃ p ∈ E i,
        p.1.2.2 < t n+v ∧ (p.1.2.1 = 0 ∨ p.1.2.2 < t n) ∧ F p.2 (t n) = v+1) := by
      apply or_congr Iff.rfl
      apply exists_congr
      intro p
      apply and_congr_right
      intro hp
      have hbound := height i hi p hp
      dsimp only [f]
      exact and_congr (by omega) (and_congr (by omega) Iff.rfl)
    obtain ⟨hp,hf,ho⟩ := mex i hi _ ht h
    dsimp only [f]
    exact ⟨by omega,mt (same _).mp hf,fun v hv hv' => (same v).mpr (ho v hv (by omega))⟩
  have all := ladder R S E mem edges f q init next rule
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    rw [ladder_end R S E mem edges i hi,final i hi]
    have diag (n : ℕ) (hn : 0 < n) : ¬ Wins (chomp (S i) (0,0,n)) ↔ F i (t n) = 1 := by
      have h := all n i hi 0 (by omega)
      rw [Nat.add_zero, early_cap _ le_rfl] at h
      exact h
    constructor
    · rintro ⟨hx,he⟩
      constructor
      · intro k hk
        by_cases h0 : k = 0
        · subst k
          have hp := (mex i hi 0 hk (start i hi).1).1
          omega
        have hh := mt (diag k (by omega)).mpr (not_not.mpr (hx k (by omega)))
        rwa [covers k hk] at hh
      · intro p hp h
        have lt := (edges i hi p hp).1
        exact ((ih p.2 lt (lt.trans hi)).mpr h) (he p hp)
    · rintro ⟨hx,he⟩
      constructor
      · intro n hn
        by_contra hl
        exact hx _ (time n).1 ((diag n hn).mp hl)
      · intro p hp
        by_contra hl
        have lt := (edges i hi p hp).1
        exact he p hp ((ih p.2 lt (lt.trans hi)).mp hl)

-- The non-poison cells occur in order of layer, then lexicographically.
-- Each natural starts with 34 board bits, then 34 slots of 15 bits each,
-- six for the reply and nine for its row index. Unused slots are zero.
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
lemma small_pairs :
    ¬ Wins (chomp (chomp (chomp Set.univ (1,2,0)) (0,0,1)) (1,1,0)) ∧
    ¬ Wins (chomp (chomp (chomp Set.univ (1,2,0)) (0,0,1)) (2,0,0)) ∧
    ¬ Wins (chomp (chomp (chomp Set.univ (1,2,0)) (0,0,2)) (0,1,1)) ∧
    ¬ Wins (chomp (chomp (chomp Set.univ (1,2,0)) (0,0,2)) (1,0,1)) ∧
    ¬ Wins (chomp (chomp (chomp Set.univ (1,2,0)) (0,0,3)) (1,0,2)) ∧
    ¬ Wins (chomp (chomp (chomp Set.univ (1,2,0)) (0,0,4)) (1,1,1)) ∧
    ¬ Wins (chomp (chomp (chomp Set.univ (1,2,0)) (0,0,5)) (0,1,3)) ∧
    ¬ Wins (chomp (chomp (chomp Set.univ (1,2,0)) (0,0,5)) (1,1,2)) ∧
    ¬ Wins (chomp (chomp (chomp Set.univ (1,2,0)) (0,0,5)) (2,0,1)) ∧
    ¬ Wins (chomp (chomp (chomp Set.univ (1,2,0)) (0,0,5)) (2,1,0)) := by
  let cell := fun i : ℕ =>
    let a := (i+1)%7
    ((⟨(if a < 5 then a/3 else 2),by split <;> omega⟩ : Fin 3),
      (⟨(if a < 5 then a%3 else a-5),by split <;> omega⟩ : Fin 3), (i+1)/7)
  let keep := fun i : ℕ => ([5546256980, 16638770941, 946921923, 6357904343, 4193511375, 8522297311, 63, 5546257023, 16638770943, 946921983, 6357904383, 4193511423, 8522297343, 8191, 5546262527, 16638771199, 946929663, 6357909503, 4193517567, 8522301439, 1048575, 5546967039, 16638803967, 947912703, 6358564863, 4194303999, 8522825727, 134217727, 5637144575, 16642998271, 1073741823, 6442450943, 4294967295, 8589934591] : List ℕ).getD i 0
  let rows : List ℕ := [
    0,
    34359738373,
    42535295865117308043602290371228336196,
    103079215169,
    1327112825591794552118160916509,
    1287457640856833766526281580567,
    39290089175193129416917007,
    98774126657371785359176414416171428756279495093125716,
    134501369478637820822387300943937574143000771,
    113878814722044302492673471727570962500741955950848049580372193345282132,
    118192406188788404965328920343686646879481521709179817114449680703431236,
    166504630616322351371863485177433239040383003953610575758700740429750339,
    171680940376415274212439552217005157057808140183201560743821459043918017,
    135199713966152703276877681897993099607539925,
    110427941548649020598956093796433832171629225026858123032818562044534861,
    5465785521203072328305841440206310342751,
    95780971439317746345900073464586443473855550253433549,
    167367348909671172276307200528750554835285294442473832405994092953084501,
    22957383607322493178247556326904503087010006049177661786395052499250934974027674345403559196893390119492,
    20157702679600237895016980525116165870443719146283691106929562127987548840814504957802410665478586376277,
    27366881068485045197748747887972257996965101961996301333478175480111306705930578576930551678268844564673,
    20472666783968991612126620845821331967402683380977420151468958242324610092635155447183984760944996657748,
    22397447421778042105574422805684610148565364643519026074405446323751487245232721992626842326134510592589,
    26946928929326706908269227438089205649092596037624976172859928663634100518448764702926721513806845976781,
    24882164245131543651661585335690509265770196832487367947899999598264214397213470966718892885349327970755,
    33359267383688858757044931632207820994832707852978265948547000953370221120376532970069,
    26946928929326706908269227438089481718946467660177105867162928390983189038071536290946588161928175035093,
    1668038087983082220974091638978911206848373750728935770309794063947054489454133487595313309283349974582658952517141903012476946897510980,
    1846908555290204227743496630526746484294032191035605134347760282470918814108454605678251216313674833476140206968256511047287039360786625,
    359954122636112550693858892589703923491600358040518971118062207,
    11738357538531285154562174642671114036392688091647,
    167367349786255875419586395836894981033499490733029717851431426913741437,
    33116433772160642623179111864054450168870307839126602301879415629137188304807715218045,
    386497795420271572527360699648060323478655469404677003885047514392437471,
    21768281384155281097064042099410271635446372700853590352010536842068142090965,
    33237850599692525658627783774097396363187611048724601145428045388464464007847366189781,
    20157702679600237895016980525116831026247891086868705131525789081739410558688024004288807883597973299327,
    24707184187148902697711785157521037440824822162942552113233471248790130906346332220174909004831700034143,
    20157702679600237895016980525116441940297590768835188497164731295058925172525324755312307219491187597535,
    1641065557198674932568395159997155710387114853668489050210323559709445648224947461249145430956916945029068861992646140238356930523900500,
    1730500790852235936678956487920874703361056199218052664408526195855712811317255792547800075695096518973724859664826986477608429006364797,
    1739018432152575079927581376294580559412077918157390322026086429382946204186876066313050526592909680166742250692942089813093909848402517,
    1739018432152575079927581376294580734392135900798377904281461256727195724734448743421636074672712283971439776848059093918902822426976853,
    1819936024505796940789517815844605454994893978239763320788919840606063801413035060492965952702457233684161442497458630912249943097893069,
    1818516417622407083581413667782317476904507989044539230375592659317534654425237995106320572586176311297582447265549107775551239963566531,
    359979329025491163988253221159032834642919006733617781735952125,
    359954122637620866730803587241331246247556302641862130538646495,
    21767942335865115212038752569852672481243990730941278468003047932221290734333,
    19426688944025738597979636714498781936640479463644088976836345073552101062757952087757,
    26946928929326706949065274174830131256545803617874238190866743155210669349264834656187812438733466184405,
    2008743739996647949467369508128003678913051710410377166802314731898512776856697795688990869284450587197218876576908213948648820631938765,
    1819936024505796940789517815844612174229120511652394993115766973969151019417809796461187237915168096178825807653322142985628250176250581,
    443437204482237643621838642173014063247167060899676230511741381457750783,
    386497795420323481216320909035472042451179395274869352990542501072873215,
    443437204486307044541018250374608279767168881403489230699186000396037855,
    64259844450654580921803246158219238694480511784750077171390253468834473702823884301055,
    64441969659300799961611016516214281494367277857632403055652473485986065617837828942559,
    64411615457859716005468829171868234284463733667030979237388536971260259885956873660127,
    386497795420323554776155328511798591359698098817423531869340159168227295,
    64350907054977661972002595935101591191824304045178122327208211440852594296206657659871,
    60016704533596648376150270509333869097115593042035930953950075694761176492767,
    59988378041151125081714012424017292915615744397735336733123688773998830708447,
    64533032323781432933975725142518409346021989871980910097874122449142559713286030451423,
    59931838935078216731037978634448701632277663751569055276713888352265541018591,
    56098606589234689877101983857853230635237360851953530861807182807295665981622887897217040270233028340349,
    24707184187148902738507831894261797406366272411851862557607991678981722396928411887084893054530841815647,
    26946928929326706958869681240281518613051827014471422058872013822847757568098220054044186925562783146749,
    74086556549850179902345395436928457385037975234788717288448943745274692562053824167164963275152565478143,
    20157702679600237895016980568595405321750959366895436944353937270848339855983184939228658876033740595679,
    1470152770552315439180431210869204571629752834136935846628888734687285114591565976005735743272171171755352317,
    3283550721280739722344894468056576441481008374038960745830248987257789796318821921407117406176141590964767142603854650713888262630417023,
    1907951651275968087691974995706036609862495720706907620024069294336095188878876265940194072087169037897328653881603401444402605138651743,
    3384342810001419584120288980478545820268329734603095128283297520677368324338716434411274822175640546556853682728917763970823234329322079,
    2366484674610891965909614819822885460146742116288469219401743093454620691164992870161530859029784222925139067182067566064366659436552957,
    2384939564094960112933356453985139371435940449896191958627273873912999147313586800822362371986536924403141809937759289388895056528745173,
    3280711507513960007928686171932009374287181913808973214852642011571739896868234852389332162161097619819894037985265257642491691316289791,
    2183355386653600386064179719788596278475922593865034033997970285465218921037171240268612454999094784066036221495927630708448453215658463,
    3472358436771590731022746160339979319868708444458949656528495075014739162416822820710724421550713184361035277506979334768762592653500639,
    60435215090853233028112043914341726188489789002200003397692923254868553759563932855037,
    86509895826358707381408232637834341826381658503321838930630840530322844153964161313693933448360767122287417492599766434397759270631262055424979184212,
    4477440110211609634360482988435117379255934216072225669948669258345164374266960138456767727295404107714601869629821826579832862582057685,
    83408397681038736182988567032264078749549198769410369070097132130169743680920046257734399559432176767378805287793487932116738790905563111875,
    101322324410148625292348704675909990409921584527512880184518581749353604107645766151935,
    1607244183240729016152232095338121938310198617601845988670135391385300991,
    101261616007267735065860295384428425827087761367869304743868167948153032127670267227135,
    103204284899492243390391834158078277644700167850856981748112030664879871033504289597439,
    105146953791720134433357365677752236662950864700799908059432024588442352655187545501663,
    94364211472889468265543501238733360936084427499456171019482608275614181912319,
    103386410204481042239026274435508148156805917465590986571545994863923514804229883651839,
    105329079098516079643689105223104523685986124172454434811938730771040839627694101589727,
    94308836173793968466668105009984148517754759430361263936512915744331766197247,
    96116866821739527874684376798341058781252934674590647287266579870657395320831,
    97928280188118719296585505586720082400831965196609206172338458872282781609951,
    91335792235785662960353485120890010858447615021835956973904410348042777019075822445567,
    113099754672620536746664212995689368991977829905112489517346405400828449050479713937375,
    5144424434016778899337505656721563199742399494830585109717973762131040930564166117783166456346929443844944844947794527,
    3865090545327597892158426416530411681966215504354804777806405189170791332697390745861826275729472505984369563838524157,
    5213377944860471477703599819957210771265853283742072464080027178608313852784750693177515914205198788813456032272557821,
    117026662778790270042422405896441967458370302847867745629373479545933817308149589701020987258598132361983,
    119266407520968074315752336757054225401166855993648312520276920935662846110513055399359167128173819275007,
    119196415497775017830603881465457995384463299003626440806732306246449464404602703091735475915278364206847,
    123675904982130626382302540629511612715240301048891011595042204382807042935953578383642804026387146564351,
    128155394466486234744924878982721201239704808738988794322656343047349905901351537487153839404922459743967,
    105302998893953326086989747265829722081424890934882147324458711388149876281615781944799324233789309215743,
    1470209324107158095349995840432321031136132028683514875290564305657193599897662357792602314009886336300182229,
    5007874385717000745840122445923545880512891185506516068661907353077414091821832053962213820481824225527652831,
    6010615544272655419112962895698876943908065110203303702276022138736352840060972435657432700309903394028582141190421509927684255538816765,
    237103045893604726496039701356174041614429591424741983265326417036209375290971359209707141793897313524877909645754311790959779258064517195007796521685,
    1819936024505796940789517815844643530655511000911342797307779515192106405844616968058315860143524396541468033226177599646183530823707389,
    1819936024505796940789517815844645770400253178715645267272011300495764043763874637096665066812403152405578901104308920827125103319933693,
    1819936024505796943862874299163399470744823061897347987276682072041554451700538182166104622786761074267717039272325205057906440032840405,
    162734730178853165770259707868832349900293063752419004082614392923895776045974293297274152119039,
    134944620852025966341054800553685311582958465909695724872900622458473992464587188468842985393737921030879,
    5130879994386869505573685561471079282435243752085571533813637176777315421675329686692816430598800019719517227084507871,
    132634883950841843166043803272739994891455940386379556287809404002106503222435895796996662973964720661471,
    5001106367050301772910561001969718905090313988884278844887486277532184746564017281489985644462068610018403295,
    3465260402354641444982225420028678923519083610920207021170916589813638764412723238706378632249163049354640527768954601065560424507058911,
    1907951651275968087691974995706128649372994589848685214917786404614419406183230950578690405228429291669831655805670049576643149803039743,
    2183355386653600386064179719788699586702155545084382195325027392733877981837317069360892325514248793478432523684131054281515854751409151,
    3371566348050910869247351647918131412237638633245119926282068107930529604837294767230302462235107025286701923679376508097511877229208543,
    171436947869632673430501014567525602691657106708655862826602584550008705032258926266340891508479,
    186207068040057474313888714838145366043383956219787726267620927156928427956517935594295590874847,
    161666477023496269124366870234123828673105427746463564632962409200245411385380110954495,
    5998825982918108493164796197283178683120007253377735820158870018491071515972147344335693791,
    7744956842978906846826577891331714717638884605898407141032228870390144294041628939952405383084909984600064578001644287,
    184149013020931339977565754391151537314370521795742637632885253907729160755857197562117653768125520375551,
    174735085901465256655066504700193025938894488290420239858561067020225725827434015206208612524262775942143,
    190868247247464752745831987612032955682374244584680201951865594358162525201421940049792495506200386955263,
    7985062825677155114732203298830809111638639415616636958969765051058636495510848743605358824270010006918288958760772351,
    8063866838143340508357928023011005230236818885851582396466736731609458396052889239725984268597123941165453068421129951,
    7576677980922095191932433823503574727654509869296950965314074266695483139785639579184720077035236651858715647,
    3465260402354641448055581903347443752595259838997822678359613527567503251896521144486009307961613360531141620974401607785031256476036831,
    1819936024505796949159981507191197948058781759989911479642796612764148374776715512607066704788567399129190655084908519539070786218321661,
    9208989852550003716964059174418542518527098332616910207885060796451175107374627774166450398686161583664442250133868896220228062838612735,
    1907951651275968087691975003633606825518746348900632379289758364069156435911868322106137903202465615050704671972656108233886599685892863,
    3371566348050910869247351651149659728447926907555522987980821016083486316883999999073340181284765065485262909396040116506047791737366495,
    83458996729183400863457023181648469722393374840649377939344148540311647095741026873797102771996283273725719152619609467541097709240092485373,
    163031122850987198554513626457547913414912442809796755920039567865396542420270826259478563225341,
    5612959422565041672411562337635101552012168800842091759225070560321638682783184801180647167,
    5345113347902266071159574340741534074169241583565361250229572283338440720081027071,
    179845832457805427938916889969559879997051807770807015200004538395526156595056798713058079141855,
    7735106341429875279381526797943039170943887275301421334499257663827150312116063794358069646125554177253514246517505791,
    7969055753220992241884632343968690139351051840859271702168117151098964140263648230458177147768990912149956782852269055,
    8047859765613783440053932601973059463930665015419135041112118875756473051285422491032395459276817792308920042589906911,
    7498793692189937182556407717736934690893901411630306862644959282138116442197835515914057586366332483717656287,
    8736260760381181261746283658597663326291985340591948305127830050868614690453334828843105482154006671173267238068796572139580409529843453,
    352532820290086190641492202360986202646595271512288163589027020427720964716806916871259087967297740757800772811724653114150135714951646019775773371093,
    1907951651275968087691974995706207180423017199108817885237884782808813497926404861877064066038186392801838807602862825541519159784931071,
    9014503709525593271461340195486191429082053012833505397113789051399315407429064551180218537018614039024654123439963659114084044966684415,
    10296408725226634333452742384706367111503513753795901081567578291753854936808702825661849750500750323600474854370178648269308607388019423,
    10480957620067315773115433228190472618735091459025273121227012093899028033529268513237257586685973757005974658326613849260368953282225119,
    83462196523098561601610411490754333016833682104433557288273725525189205685963125554718085820663045069894370476252938857326269206468660390613,
    83458996729183400863465638676570129737454913035495293119371856891236544572947167778168262160211202961880613941337063734959424558515576988413,
    254873941534114641582732752135804090500502844624881953356713779694431040347284361749145078562815,
    197482493700340296546810968369087994783570963588160692270541331022792595227620435740416878500347102199551,
    195417729016316071243729152492184039368383676489028033768512342391242626329892671066370007541769521557247,
    9872665177584287115355683488743856272231155246177748510056050358295705883509842493131402148005618445933552072094215935,
    248891634737823911383900316317114952092309911425698511219229020699573280984913823331701893888083322334207,
    9187952938149665684093617047108156610715187052031012183070704280570550911077859492153712929581693055548882687,
    8047695372904393406445773398937772468020302424748807610771760715143419446035211479053147754277085129898196444559700562976008927,
    9876359124865557527110010945268408285088231311055339440933316893822166650784460112132395074238524633993462511186308863,
    5130880002691702010638261167822781748436147118137266775103022999035801043106865991894844626328138955681759159634849503,
    9268230044179124036223269472248454536479575797382858289380282365134178764529182225470938053914231942587706367,
    9340463981866813703893188035112063793198113172929295608580532699195006816353142013064037650032985599135410175,
    9955163137331729027319131847756919282098366613190384937889046149489300950999115670931223283654353114344201247316339711,
    10033967149797926074616718215824843543841104713766549390634621992219444765388598884873922652955681703017066495510407167,
    5130879999387910430082301826664790967909835854519465861379896406450803300822904728978712588399439993802930023302262751,
    9074774557108288356682329214710515046751017497114721468769258277486803431332112626266950442384829843163120737501538271,
    9264762394377795336408566080566912722243274690129534098253909063410596985006147694467411589946196976523668479,
    9338170483250823624276278575303559287131612667545182071359794516299424472041310397366615080867676037990967295,
    313021104006003836514361281032813448516660922824111013301551373422181098569193795178386550182633651154367997339647,
    9009767841226147719462944294520401034260128957289587829380575080710938880961868472430890017861452646551390298641130463,
    2183355386653600386064179719788762579523110646896580666725727265926098343039360902868108488021711892247107617671229868642204613099204607,
    2183355386653600389137536203107529438367959473609294772363040072875577979361851959967176256181235620438048165671457293690117082443755519,
    1819936024505796940789517815844681501328174585067310909765170722967366995616115907250621384274981264269479505234080738391112088624135933,
    422809623654799807754348034600135604432097323640491751454132641135936555486957457741404020121502511952867165541226017278882247497861220166259644262141,
    11382407991019875094579059163371328926415352829312299867608164723116205828084722978057376525929632099742293512476233201437210024305061631,
    425706606309501502304060743429052625858334879933392455548453205625870450602269073593667802763518714231988512317429548914598858321439977025379798969087,
    1907951651275968087691974995706198291436071680948357237999265422701538934250989793041745023065230075866418611875567096429858716610785279,
    11559858851443607245592077671156481733953695902402765122212750487418809808275439740014788336112720384835318438817922265325533965438806015,
    11744407746284288688328125006050750304869003524714421690915433650064034851548346567446589495545565638139622306341563281767437737670174431,
    1907951651275968087691974998937737841366082440808003876869489062517842694360085829272982686284061553857984649935791675045794760700751871,
    9941618688428055705058840155719503841719618891955055659360445019881155940438689888729361897698810613388095571226623999,
    271289082032108729584069058880266477806936630311526180237028272881844972497579892249633849719789909962719,
    5130879994386936697915950904711341640189139693563578409465881161872942075589522289140915397600126745359203690324684767,
    5001180348618952655943092920447450899116525244207541928391438931496589439688720524832962297620760600174358495,
    419662901116082932909499918034965475612212675849158269476501315736649619263305111771545774778185729770180440022859720394926111620695158746128112234207,
    351783600638010352505953934427876187536497190951510154906378489228156415602140952506629963710356126815885176404418479220783182783710423934880361578237,
    12917003031964310739612999702016118445838554758876438157407082035734470323893237540792228699559029423138439602644117548019727457546529791,
    13007857872501261600931665178002137385538848106262445947337157608802983173192684855391744383689335850633331389308924043757932974913482719,
    8641147099194060837110972488057541813196271725221780842886423070912626012932401604064834719432102741688304686559471753524016383385759455,
    13094453892388042887552661729714077855597378151999424031296981898861302680320839417552624377475703476216771367225525537504479344548212703,
    11640776443796829115770125960536855224579664084112210908587962952230308979200115215558220539370746611822534494393765178548580152624931839,
    9552534718330349159015320402753080101025217639563747576593102290682701610552731291056113079900142283737160309683906230976947018727024607,
    477702450608552802766816394085872152473683876590399777308258042628569508242615275634163460028467447076695042220118001564682105728175967840316014291679,
    480899121127053694775360796154310047778723191766708454357818303502178532192812759326375851937636116806722465785556610734830267174546708632518570107871,
    402613877728170619723950691211852804247811896488098229886743396838322180532796424022760847647325223300238367809989332717671295526926426367967,
    12156750224281583126090253811752267629456897007443434550975304811869910693615256881441693492870338605897159041976073983,
    12398087522668771194720324142639538674509283712078790080219726407493472326359458591204413938844204843252388016262867967,
    404409427855224114142717969239874967881859797959350160749518768806834579452252805705905641024043425852645180567551,
    2183355386653600399633245603672115662761352594976661454944292011653951631955916211255733045434290083729229694178524873110887785137782783,
    463567172727725765746628315835755161274646937327165405485003646039743569721521962079523733783873092470121886355955669983442179500397519098324427292671,
    12915583425080920891004383406316948408223641812849838033415555621173172847504776755931695768979215056558294588882046663437134987248527359,
    13090195071737873315928349293102650873685079293644514493853825497146099336128739901230939330327393864704492031709593693522206352712498943,
    12830407012077529449918646681023949881565582662172552966786530688810097499268117484395231981579197050021200886270573362291629255616986879,
    11643615657564073839275401186388701789560359677749282490084595063951609122915809802157583533751611009462290416091894721322443125359339263,
    575650432678280611082424092782692425853859916124654600102041818619745146724400414091716012143930465343874718696109459860768648148585390837220160792319,
    576599444237576773512852819486420725147991906632562363524232990687774669380264983964710622557501668166452028394805238347362038730097181453908555556575,
    14751135125304006262209697968756321567860009747811931766367631574421597115431585506010229925832732758783084546829754762098345035473185791,
    14841989965840957123607167457135099824362695954877718859386431701089442410409610902947855433898292577576592411003833474890705441899374591,
    14638986181516207533043331304794843361196073570914760549582547391333853922831527796475357329658692987863486787750463205688939481662713823,
    14830633110773838253064034817523685578338021001315939149072120435787688480607401273766450513535445192106180160343293815851186916387186687,
    502256485539595634697691552633596971086399675506351327347343541344191565584715209957952563906806305153936749610478447156207750968844888003276745387871674133205,
    537011823336929385202712258950896577449364680139379749520986667425116277918021846112533719211299271074965096217846364039139846267417146910431,
    12145668410038910101640742497315101710168981225362663780844307447607263835617433234514130464926484836800378902773366783,
    8641147099194060840184328965714881180054377451014233774981062020241665654687035018553279263241678656974280220001497221477020148962947039,
    14562327425896646975294462996022048207695355269341494871107648135675616663914999156417225198138522719818960653323791359458083187996323583,
    9552534718330349153332812324552552258732680344999912692064620553597085239025508945582228641301695307468367001610514496560041377664593887,
    602022964431353391325429573360269991787784611422760523932538408433049550519065758592524674000846040332170966313536227616386269080914773001801928141823,
    614260218748592171727285971451930800138849056916295237596055087501649744158851574723386895236347088065518295397986492091350708441899989721404920686591,
    605219634946871598417131348483617144196900534150181681495672806983910369401659221456748343116819955987563389816539417044784081780813403287653473972191,
    15012342791847739989833603671215922851979089299702640820996538041226267850307047546579512831268095298918899818176396564305059209624545279,
    614859594470249470669363187209177806169074669904084797801860323057955014063176676025201914416193811790198613051628536303903257732431049578758169289727,
    566829646644807175375830687458493338644011909430596246574740682953590636483117698186876916142891152983464976368003457797733189392375087460063,
    16694307447985688342213252328641815763973228028485009526277931158723131779217514642455073518783749423275186350227844247773478655,
    406854040546135196444541868960675022472936102578126902467856373701563060400147076780011688096814865813165516914687,
    16782888948045396063982772704824227505565275713002240731938629517644714562976393485497232348782412127933770396675239380583312383,
    14278406033135183799111521210425208455277577579165977575940296997866078791590307618954620776350212447103184606566844697865097845405122559,
    601873120500936219213410594812827815860769417170939585977575474998684423943487449451490041034287218608157790822527347901471055431694313514938869869567,
    8641147099194603839074113456478802557957515884957613937023029874063440243474025035244648948012243130868720116984870008531186884682411999,
    655717039496788378207207576412984859478002710813142562320739901370460075974238914999660125814124300538943056774157400270737905939370451326292618078207,
    672499559703287416489995353645000471874207333892127855969715321961766384412370554390527547163085548897435636663096321324139697972378735427308202717151,
    9552534718330892034095382235367663855544316339955408443710210146159559856552808294640439328924262162643564204943393721362193573735559135,
    653519329126094247045829121265891412158750903067249340329193151892358367411541725534105130706128849576550771380173928477788435970339370758534360825599,
    656715999644593767714124169265345494407650320782496954172371049887137591275680941521215054215465556601758175335766418083766938996001885270780769691391,
    620421027354695523331914757581937047801155123300243135847058880988724851903350191349706437792278187909462258730763972473933062261501391629311,
    626329127407473427172746846277793066947637709231726422242676478315995604217121308539935776192721296976948444862270085202241369756205013233631,
    669502681708645012759078059655592724877672059468691892725787506386893908311766886678576243587534879821801304210284599883900837632609800827257266333695,
    672699352237100300382895928265963932528549660385537643651232083083768758711830505299207089148501578912570326115083680895881955609700158125303844270047,
    629212948061743017138742909061251750260530518796385989879720800696931604596784507060151039207848745767599498397093736627649482891385369782271,
    8047695378499731145033386409052765913111522121594642488814473322729664058495083774074335836170717051925932612831918170660401119,
    19478426063933773134266636125540066257431979415558253954411412347621016411148499228882248921583648113992596138077261260663976803687596031,
    688532860257711905640308349575488723946964887544980507397961500054253586776556864635154216838905016063631840124422977588566854979156627624614201651167,
    553723270860863986164883169488464391838947628304369961255010757669584547278190953272889406880785017651651946711513067100309773343164885675778564550655,
    691879375348104468482028278133631319590835975683343205825416418569724084760571089040069334836491724164240706366668660798715177147223479825924833505023,
    713257109345915019295218100189207170131157836905488396656382833307610640130890008080425076240585864503147329926839393236496998191300805589195658981343,
    647077562164483891437252712898318033982802225452716664356982711099519106642819563150178337190265964666628231071565162153078106501167489478623,
    707862727934282051539382472680059966865971148848233426744284115408417235331742475250249334844799779833954144976313800031796609004984067762585219491839,
    605219635602869449241110898539000949296241679601674080863544079647553350357769896080062558907901903495709160416603447442772843300848788181180983930847,
    21839232312290208747756536163940993795934509384181351209476360836690709333546907859256147142398244863373067324633772384914007970750656479,
    837934365141409599790689271185990726839479735195570694983905780658016474235254029790858290896658778521315942666215561781059188479171852326298157928260121751551,
    707013611675586395553389957112041205639399531054396608099914232177798310548622195304590694784985195179661558476268637737586395648069251792586258382847,
    841849445060549092622680349760561903094732906683697830366420137531535113720751697018201338994621055988734075479125136082191512679187499007848885377287591522271,
    755187681468288436434444271700432997277468867220479858189705674819018221418109834771957926599622473071472531353999323502743274443116553327617001123807,
    783123246218364083272557990645892874224282624929850600952462746071434318302571718249524016438608702667308262991960096086486303978881228579521981625164225314815,
    24524889234060823147204419142481674317913378277312247740786009208933887195052507879800809544709774841721492341049041309780888966974702404809897328728336383,
    863033781606015705372064746333216067852476570795733509110170023357085945920109739655536505238464921990251148184373459189911719565676473868479959659177953329151,
    831793194711604123337593211676516001066824725373931153559718182904598389158963152950008522343157133596385472854846865392099002420838444934693035010717744885727]
  let row := fun r : ℕ => rows.getD r 0
  let mask := fun r => row r % 17179869184
  let slot := fun r i => row r >>> (34+15*i)
  let reply := fun r i => slot r i % 64
  let dest := fun r i => slot r i / 64 % 512
  have hn : ∀ i : ℕ, i < 34 → cell i ≠ (0,0,0) := by decide +kernel
  have hp : ∀ i : ℕ, i < 34 → ∀ j : ℕ, j < 34 →
      ((keep i).testBit j = true ↔ ¬ cell i ≤ cell j) := by decide +kernel
  have checked := finite_table 34 258 cell keep mask reply dest hn hp (by decide +kernel)
  have eqboard (n : ℕ) (hn' : n ≤ 5) (d : Cell) (r : ℕ) (hr : r < 258)
      (hc : ∀ u v : Fin 3, ∀ t : Fin 5,
        (¬ ((1,2,0) : Cell) ≤ (u,v,t.val) ∧ t.val < n ∧ ¬ d ≤ (u,v,t.val)) ↔
        ((u,v,t.val) = ((0,0,0) : Cell) ∨ ∃ i : ℕ, i < 34 ∧
          (mask r).testBit i = true ∧ cell i = (u,v,t.val))) :
      ¬ Wins (chomp (chomp (chomp Set.univ (1,2,0)) (0,0,n)) d) := by
    apply mt _ (checked r hr)
    suffices eq : chomp (chomp (chomp Set.univ (1,2,0)) (0,0,n)) d =
        insert (0,0,0) {c : Cell | ∃ i < 34, (mask r).testBit i = true ∧ cell i = c} by
      rw [eq]
      exact id
    ext ⟨u,v,t⟩
    change (((u,v,t) ∈ chomp (chomp Set.univ (1,2,0)) (0,0,n)) ∧ ¬ d ≤ (u,v,t)) ↔
      ((u,v,t) = ((0,0,0) : Cell) ∨ ∃ i < 34, (mask r).testBit i = true ∧ cell i = (u,v,t))
    rw [slice_mem]
    change (((True ∧ ¬ ((1,2,0) : Cell) ≤ (u,v,t)) ∧ t < n) ∧ ¬ d ≤ (u,v,t)) ↔ _
    rw [true_and, and_assoc]
    by_cases hlt : t < 5
    · exact hc u v ⟨t,hlt⟩
    · have hne : t ≠ 0 := by omega
      have nt : ¬ t < n := by omega
      simp only [nt,and_false,false_and,Prod.mk.injEq,hne, false_or, false_iff]
      rintro ⟨i,hi,_,he⟩
      have he' : (i+1)/7 = t := congrArg (fun x : Cell => x.2.2) he
      omega
  exact ⟨eqboard 1 (by decide) (1,1,0) 5 (by decide) (by decide +kernel),
    eqboard 1 (by decide) (2,0,0) 6 (by decide) (by decide +kernel),
    eqboard 2 (by decide) (0,1,1) 29 (by decide) (by decide +kernel),
    eqboard 2 (by decide) (1,0,1) 30 (by decide) (by decide +kernel),
    eqboard 3 (by decide) (1,0,2) 139 (by decide) (by decide +kernel),
    eqboard 4 (by decide) (1,1,1) 226 (by decide) (by decide +kernel),
    eqboard 5 (by decide) (0,1,3) 254 (by decide) (by decide +kernel),
    eqboard 5 (by decide) (1,1,2) 256 (by decide) (by decide +kernel),
    eqboard 5 (by decide) (2,0,1) 255 (by decide) (by decide +kernel),
    eqboard 5 (by decide) (2,1,0) 257 (by decide) (by decide +kernel)⟩
-- The 40 rows are the subshapes of the nine cells outside the strip.
-- The low five bits of an entry give F and the upper bits give Q.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma special_pair :
    ¬ Wins (chomp (chomp (chomp Set.univ (1,2,0)) (0,2,1)) (1,0,2)) := by
  let edges : List (List (Cell × ℕ)) := [
    [],
    [((1,0,0),0)],
    [((1,0,0),0), ((2,0,0),1)],
    [((1,0,0),0), ((1,1,0),1)],
    [((1,0,0),0), ((1,1,0),2), ((2,0,0),3)],
    [((1,0,0),0), ((1,1,0),2), ((2,0,0),3), ((2,1,0),4)],
    [((1,0,0),0), ((1,0,1),1)],
    [((1,0,0),0), ((1,0,1),2), ((2,0,0),6)],
    [((1,0,0),0), ((1,0,1),2), ((2,0,0),6), ((2,0,1),7)],
    [((1,0,0),0), ((1,0,1),3), ((1,1,0),6)],
    [((1,0,0),0), ((1,0,1),4), ((1,1,0),7), ((2,0,0),9)],
    [((1,0,0),0), ((1,0,1),5), ((1,1,0),7), ((2,0,0),9), ((2,1,0),10)],
    [((1,0,0),0), ((1,0,1),4), ((1,1,0),8), ((2,0,0),9), ((2,0,1),10)],
    [((1,0,0),0), ((1,0,1),5), ((1,1,0),8), ((2,0,0),9), ((2,0,1),11), ((2,1,0),12)],
    [((1,0,0),0), ((1,0,1),3), ((1,1,0),6), ((1,1,1),9)],
    [((1,0,0),0), ((1,0,1),4), ((1,1,0),7), ((1,1,1),10), ((2,0,0),14)],
    [((1,0,0),0), ((1,0,1),5), ((1,1,0),7), ((1,1,1),11), ((2,0,0),14), ((2,1,0),15)],
    [((1,0,0),0), ((1,0,1),4), ((1,1,0),8), ((1,1,1),12), ((2,0,0),14), ((2,0,1),15)],
    [((1,0,0),0), ((1,0,1),5), ((1,1,0),8), ((1,1,1),13), ((2,0,0),14), ((2,0,1),16), ((2,1,0),17)],
    [((1,0,0),0), ((1,0,1),5), ((1,1,0),8), ((1,1,1),13), ((2,0,0),14), ((2,0,1),16), ((2,1,0),17), ((2,1,1),18)],
    [((0,2,0),0)],
    [((0,2,0),1), ((1,0,0),20)],
    [((0,2,0),2), ((1,0,0),20), ((2,0,0),21)],
    [((0,2,0),3), ((1,0,0),20), ((1,1,0),21)],
    [((0,2,0),4), ((1,0,0),20), ((1,1,0),22), ((2,0,0),23)],
    [((0,2,0),5), ((1,0,0),20), ((1,1,0),22), ((2,0,0),23), ((2,1,0),24)],
    [((0,2,0),6), ((1,0,0),20), ((1,0,1),21)],
    [((0,2,0),7), ((1,0,0),20), ((1,0,1),22), ((2,0,0),26)],
    [((0,2,0),8), ((1,0,0),20), ((1,0,1),22), ((2,0,0),26), ((2,0,1),27)],
    [((0,2,0),9), ((1,0,0),20), ((1,0,1),23), ((1,1,0),26)],
    [((0,2,0),10), ((1,0,0),20), ((1,0,1),24), ((1,1,0),27), ((2,0,0),29)],
    [((0,2,0),11), ((1,0,0),20), ((1,0,1),25), ((1,1,0),27), ((2,0,0),29), ((2,1,0),30)],
    [((0,2,0),12), ((1,0,0),20), ((1,0,1),24), ((1,1,0),28), ((2,0,0),29), ((2,0,1),30)],
    [((0,2,0),13), ((1,0,0),20), ((1,0,1),25), ((1,1,0),28), ((2,0,0),29), ((2,0,1),31), ((2,1,0),32)],
    [((0,2,0),14), ((1,0,0),20), ((1,0,1),23), ((1,1,0),26), ((1,1,1),29)],
    [((0,2,0),15), ((1,0,0),20), ((1,0,1),24), ((1,1,0),27), ((1,1,1),30), ((2,0,0),34)],
    [((0,2,0),16), ((1,0,0),20), ((1,0,1),25), ((1,1,0),27), ((1,1,1),31), ((2,0,0),34), ((2,1,0),35)],
    [((0,2,0),17), ((1,0,0),20), ((1,0,1),24), ((1,1,0),28), ((1,1,1),32), ((2,0,0),34), ((2,0,1),35)],
    [((0,2,0),18), ((1,0,0),20), ((1,0,1),25), ((1,1,0),28), ((1,1,1),33), ((2,0,0),34), ((2,0,1),36), ((2,1,0),37)],
    [((0,2,0),19), ((1,0,0),20), ((1,0,1),25), ((1,1,0),28), ((1,1,1),33), ((2,0,0),34), ((2,0,1),36), ((2,1,0),37), ((2,1,1),38)]]
  let data : List (List ℕ) := [
    [2, 3, 4, 3, 4, 4, 4, 3, 5, 4, 3, 3, 5, 5, 4, 3, 3, 5, 5, 5, 2, 3, 4, 3, 4, 4, 4, 3, 5, 4, 3, 3, 5, 5, 4, 3, 3, 5, 5, 5],
    [34, 65, 132, 67, 129, 133, 129, 67, 261, 132, 65, 70, 257, 259, 132, 65, 70, 257, 259, 259, 35, 68, 129, 65, 130, 132, 130, 65, 257, 129, 68, 69, 261, 258, 129, 68, 69, 261, 258, 258],
    [34, 32, 193, 99, 64, 325, 64, 99, 389, 193, 32, 548, 128, 198, 196, 32, 550, 128, 193, 199, 65, 162, 64, 32, 99, 196, 99, 32, 128, 64, 162, 291, 389, 162, 64, 164, 290, 386, 165, 166],
    [34, 0, 96, 99, 32, 421, 32, 99, 449, 96, 0, 385, 64, 611, 228, 0, 774, 64, 96, 1127, 32, 99, 32, 0, 99, 228, 100, 0, 64, 32, 100, 197, 449, 102, 32, 193, 162, 228, 321, 579],
    [34, 0, 32, 99, 0, 449, 0, 99, 224, 32, 0, 192, 32, 355, 228, 0, 902, 32, 32, 1575, 0, 99, 0, 0, 99, 228, 162, 0, 32, 0, 162, 355, 224, 546, 0, 96, 101, 228, 160, 355],
    [34, 0, 0, 99, 0, 224, 0, 99, 96, 0, 0, 96, 0, 228, 228, 0, 961, 0, 0, 1795, 0, 99, 0, 0, 99, 228, 100, 0, 0, 0, 100, 229, 96, 290, 0, 32, 290, 228, 64, 229],
    [34, 0, 0, 99, 0, 96, 0, 99, 32, 0, 0, 32, 0, 228, 228, 0, 480, 0, 0, 961, 0, 99, 0, 0, 99, 228, 162, 0, 0, 0, 162, 355, 32, 162, 0, 0, 162, 228, 32, 355],
    [34, 0, 0, 99, 0, 32, 0, 99, 0, 0, 0, 0, 0, 228, 228, 0, 224, 0, 0, 480, 0, 99, 0, 0, 99, 228, 100, 0, 0, 0, 100, 229, 0, 99, 0, 0, 99, 228, 0, 229],
    [34, 0, 0, 99, 0, 0, 0, 99, 0, 0, 0, 0, 0, 228, 228, 0, 96, 0, 0, 224, 0, 99, 0, 0, 99, 228, 162, 0, 0, 0, 162, 355, 0, 101, 0, 0, 101, 228, 0, 355],
    [34, 0, 0, 99, 0, 0, 0, 99, 0, 0, 0, 0, 0, 228, 228, 0, 32, 0, 0, 96, 0, 99, 0, 0, 99, 228, 100, 0, 0, 0, 100, 229, 0, 290, 0, 0, 290, 228, 0, 229],
    [34, 0, 0, 99, 0, 0, 0, 99, 0, 0, 0, 0, 0, 228, 228, 0, 0, 0, 0, 32, 0, 99, 0, 0, 99, 228, 162, 0, 0, 0, 162, 355, 0, 162, 0, 0, 162, 228, 0, 355],
    [34, 0, 0, 99, 0, 0, 0, 99, 0, 0, 0, 0, 0, 228, 228, 0, 0, 0, 0, 0, 0, 99, 0, 0, 99, 228, 100, 0, 0, 0, 100, 229, 0, 99, 0, 0, 99, 228, 0, 229],
    [34, 0, 0, 99, 0, 0, 0, 99, 0, 0, 0, 0, 0, 228, 228, 0, 0, 0, 0, 0, 0, 99, 0, 0, 99, 228, 162, 0, 0, 0, 162, 355, 0, 101, 0, 0, 101, 228, 0, 355],
    [34, 0, 0, 99, 0, 0, 0, 99, 0, 0, 0, 0, 0, 228, 228, 0, 0, 0, 0, 0, 0, 99, 0, 0, 99, 228, 100, 0, 0, 0, 100, 229, 0, 290, 0, 0, 290, 228, 0, 229],
    [34, 0, 0, 99, 0, 0, 0, 99, 0, 0, 0, 0, 0, 228, 228, 0, 0, 0, 0, 0, 0, 99, 0, 0, 99, 228, 162, 0, 0, 0, 162, 355, 0, 162, 0, 0, 162, 228, 0, 355]]
  let E := fun i => edges.getD i []
  let F := fun i t => ((data.getD t []).getD i 0) % 32
  let Q := fun i t => ((data.getD t []).getD i 0) / 32
  let P := fun i : ℕ => (551922171905:ℕ).testBit i
  let S := fun i => {c : Cell | (c.1 = 0 ∧ c.2.1 ≤ 1) ∨ ∃ j, (c,j) ∈ E i}
  let t := fun n : ℕ => if n < 15 then n else 11 + (n-11)%4
  let jump := fun k : ℕ => if k = 14 then 11 else k+1
  have edge := ladder_edges 40 E (by decide +kernel)
  have time (n : ℕ) : t n < 15 ∧ t (n+1) = jump (t n) ∧
      (t n = n ∨ (2 ≤ t n ∧ 2 ≤ n ∧ 0 < t n ∧ 0 < n)) := by
    dsimp only [t,jump]
    split_ifs <;> omega
  have out := ladder_period 40 15 7 2 S E (fun _ _ _ => Iff.rfl) edge
    (by decide +kernel) t jump rfl time (by decide +kernel) F Q P
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hl := (out 39 (by decide)).mpr (by decide +kernel)
  have eq : chomp (chomp (chomp Set.univ (1,2,0)) (0,2,1)) (1,0,2) = S 39 := by
    have top : E 39 = [((0,2,0),19), ((1,0,0),20), ((1,0,1),25), ((1,1,0),28), ((1,1,1),33), ((2,0,0),34), ((2,0,1),36), ((2,1,0),37), ((2,1,1),38)] := by decide +kernel
    ext ⟨i,j,k⟩
    change _ ↔ ((i = 0 ∧ j ≤ 1) ∨ ∃ r, (((i,j,k) : Cell),r) ∈ E 39)
    rw [top]
    fin_cases i <;> fin_cases j <;> simp [chomp,exists_or] <;> omega
  rwa [eq]

-- Here we interchange the first two coordinates to use the same strip.
-- The low five bits of an entry give F and the upper bits give Q.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma rotated_pair :
    ¬ Wins (chomp (chomp (chomp Set.univ (2,1,0)) (1,0,2)) (0,2,4)) := by
  let edges : List (List (Cell × ℕ)) := [
    [],
    [((0,2,0),0)],
    [((0,2,0),0), ((0,2,1),1)],
    [((0,2,0),0), ((0,2,1),1), ((0,2,2),2)],
    [((0,2,0),0), ((0,2,1),1), ((0,2,2),2), ((0,2,3),3)],
    [((1,0,0),0)],
    [((1,0,0),1), ((0,2,0),5)],
    [((1,0,0),2), ((0,2,0),5), ((0,2,1),6)],
    [((1,0,0),3), ((0,2,0),5), ((0,2,1),6), ((0,2,2),7)],
    [((1,0,0),4), ((0,2,0),5), ((0,2,1),6), ((0,2,2),7), ((0,2,3),8)],
    [((1,0,0),0), ((1,1,0),5)],
    [((1,0,0),1), ((1,1,0),6), ((0,2,0),10)],
    [((1,0,0),1), ((1,1,0),6), ((0,2,0),10), ((1,2,0),11)],
    [((1,0,0),2), ((1,1,0),7), ((0,2,0),10), ((0,2,1),11)],
    [((1,0,0),2), ((1,1,0),7), ((0,2,0),10), ((0,2,1),12), ((1,2,0),13)],
    [((1,0,0),3), ((1,1,0),8), ((0,2,0),10), ((0,2,1),11), ((0,2,2),13)],
    [((1,0,0),3), ((1,1,0),8), ((0,2,0),10), ((0,2,1),12), ((0,2,2),14), ((1,2,0),15)],
    [((1,0,0),4), ((1,1,0),9), ((0,2,0),10), ((0,2,1),11), ((0,2,2),13), ((0,2,3),15)],
    [((1,0,0),4), ((1,1,0),9), ((0,2,0),10), ((0,2,1),12), ((0,2,2),14), ((0,2,3),16), ((1,2,0),17)],
    [((1,0,0),0), ((2,0,0),5)],
    [((1,0,0),1), ((2,0,0),6), ((0,2,0),19)],
    [((1,0,0),2), ((2,0,0),7), ((0,2,0),19), ((0,2,1),20)],
    [((1,0,0),3), ((2,0,0),8), ((0,2,0),19), ((0,2,1),20), ((0,2,2),21)],
    [((1,0,0),4), ((2,0,0),9), ((0,2,0),19), ((0,2,1),20), ((0,2,2),21), ((0,2,3),22)],
    [((1,0,0),0), ((2,0,0),10), ((1,1,0),19)],
    [((1,0,0),1), ((2,0,0),11), ((1,1,0),20), ((0,2,0),24)],
    [((1,0,0),1), ((2,0,0),12), ((1,1,0),20), ((0,2,0),24), ((1,2,0),25)],
    [((1,0,0),2), ((2,0,0),13), ((1,1,0),21), ((0,2,0),24), ((0,2,1),25)],
    [((1,0,0),2), ((2,0,0),14), ((1,1,0),21), ((0,2,0),24), ((0,2,1),26), ((1,2,0),27)],
    [((1,0,0),3), ((2,0,0),15), ((1,1,0),22), ((0,2,0),24), ((0,2,1),25), ((0,2,2),27)],
    [((1,0,0),3), ((2,0,0),16), ((1,1,0),22), ((0,2,0),24), ((0,2,1),26), ((0,2,2),28), ((1,2,0),29)],
    [((1,0,0),4), ((2,0,0),17), ((1,1,0),23), ((0,2,0),24), ((0,2,1),25), ((0,2,2),27), ((0,2,3),29)],
    [((1,0,0),4), ((2,0,0),18), ((1,1,0),23), ((0,2,0),24), ((0,2,1),26), ((0,2,2),28), ((0,2,3),30), ((1,2,0),31)],
    [((1,0,0),0), ((1,0,1),5)],
    [((1,0,0),1), ((1,0,1),6), ((0,2,0),33)],
    [((1,0,0),2), ((1,0,1),7), ((0,2,0),33), ((0,2,1),34)],
    [((1,0,0),3), ((1,0,1),8), ((0,2,0),33), ((0,2,1),34), ((0,2,2),35)],
    [((1,0,0),4), ((1,0,1),9), ((0,2,0),33), ((0,2,1),34), ((0,2,2),35), ((0,2,3),36)],
    [((1,0,0),0), ((1,0,1),10), ((1,1,0),33)],
    [((1,0,0),1), ((1,0,1),11), ((1,1,0),34), ((0,2,0),38)],
    [((1,0,0),1), ((1,0,1),12), ((1,1,0),34), ((0,2,0),38), ((1,2,0),39)],
    [((1,0,0),2), ((1,0,1),13), ((1,1,0),35), ((0,2,0),38), ((0,2,1),39)],
    [((1,0,0),2), ((1,0,1),14), ((1,1,0),35), ((0,2,0),38), ((0,2,1),40), ((1,2,0),41)],
    [((1,0,0),3), ((1,0,1),15), ((1,1,0),36), ((0,2,0),38), ((0,2,1),39), ((0,2,2),41)],
    [((1,0,0),3), ((1,0,1),16), ((1,1,0),36), ((0,2,0),38), ((0,2,1),40), ((0,2,2),42), ((1,2,0),43)],
    [((1,0,0),4), ((1,0,1),17), ((1,1,0),37), ((0,2,0),38), ((0,2,1),39), ((0,2,2),41), ((0,2,3),43)],
    [((1,0,0),4), ((1,0,1),18), ((1,1,0),37), ((0,2,0),38), ((0,2,1),40), ((0,2,2),42), ((0,2,3),44), ((1,2,0),45)],
    [((1,0,0),0), ((1,0,1),10), ((1,1,0),33), ((1,1,1),38)],
    [((1,0,0),1), ((1,0,1),11), ((1,1,0),34), ((1,1,1),39), ((0,2,0),47)],
    [((1,0,0),1), ((1,0,1),12), ((1,1,0),34), ((1,1,1),40), ((0,2,0),47), ((1,2,0),48)],
    [((1,0,0),2), ((1,0,1),13), ((1,1,0),35), ((1,1,1),41), ((0,2,0),47), ((0,2,1),48)],
    [((1,0,0),2), ((1,0,1),14), ((1,1,0),35), ((1,1,1),42), ((0,2,0),47), ((0,2,1),49), ((1,2,0),50)],
    [((1,0,0),2), ((1,0,1),14), ((1,1,0),35), ((1,1,1),42), ((0,2,0),47), ((0,2,1),49), ((1,2,0),50), ((1,2,1),51)],
    [((1,0,0),3), ((1,0,1),15), ((1,1,0),36), ((1,1,1),43), ((0,2,0),47), ((0,2,1),48), ((0,2,2),50)],
    [((1,0,0),3), ((1,0,1),16), ((1,1,0),36), ((1,1,1),44), ((0,2,0),47), ((0,2,1),49), ((0,2,2),51), ((1,2,0),53)],
    [((1,0,0),3), ((1,0,1),16), ((1,1,0),36), ((1,1,1),44), ((0,2,0),47), ((0,2,1),49), ((0,2,2),52), ((1,2,0),53), ((1,2,1),54)],
    [((1,0,0),4), ((1,0,1),17), ((1,1,0),37), ((1,1,1),45), ((0,2,0),47), ((0,2,1),48), ((0,2,2),50), ((0,2,3),53)],
    [((1,0,0),4), ((1,0,1),18), ((1,1,0),37), ((1,1,1),46), ((0,2,0),47), ((0,2,1),49), ((0,2,2),51), ((0,2,3),54), ((1,2,0),56)],
    [((1,0,0),4), ((1,0,1),18), ((1,1,0),37), ((1,1,1),46), ((0,2,0),47), ((0,2,1),49), ((0,2,2),52), ((0,2,3),55), ((1,2,0),56), ((1,2,1),57)],
    [((1,0,0),0), ((1,0,1),19), ((2,0,0),33)],
    [((1,0,0),1), ((1,0,1),20), ((2,0,0),34), ((0,2,0),59)],
    [((1,0,0),2), ((1,0,1),21), ((2,0,0),35), ((0,2,0),59), ((0,2,1),60)],
    [((1,0,0),3), ((1,0,1),22), ((2,0,0),36), ((0,2,0),59), ((0,2,1),60), ((0,2,2),61)],
    [((1,0,0),4), ((1,0,1),23), ((2,0,0),37), ((0,2,0),59), ((0,2,1),60), ((0,2,2),61), ((0,2,3),62)],
    [((1,0,0),0), ((1,0,1),24), ((2,0,0),38), ((1,1,0),59)],
    [((1,0,0),1), ((1,0,1),25), ((2,0,0),39), ((1,1,0),60), ((0,2,0),64)],
    [((1,0,0),1), ((1,0,1),26), ((2,0,0),40), ((1,1,0),60), ((0,2,0),64), ((1,2,0),65)],
    [((1,0,0),2), ((1,0,1),27), ((2,0,0),41), ((1,1,0),61), ((0,2,0),64), ((0,2,1),65)],
    [((1,0,0),2), ((1,0,1),28), ((2,0,0),42), ((1,1,0),61), ((0,2,0),64), ((0,2,1),66), ((1,2,0),67)],
    [((1,0,0),3), ((1,0,1),29), ((2,0,0),43), ((1,1,0),62), ((0,2,0),64), ((0,2,1),65), ((0,2,2),67)],
    [((1,0,0),3), ((1,0,1),30), ((2,0,0),44), ((1,1,0),62), ((0,2,0),64), ((0,2,1),66), ((0,2,2),68), ((1,2,0),69)],
    [((1,0,0),4), ((1,0,1),31), ((2,0,0),45), ((1,1,0),63), ((0,2,0),64), ((0,2,1),65), ((0,2,2),67), ((0,2,3),69)],
    [((1,0,0),4), ((1,0,1),32), ((2,0,0),46), ((1,1,0),63), ((0,2,0),64), ((0,2,1),66), ((0,2,2),68), ((0,2,3),70), ((1,2,0),71)],
    [((1,0,0),0), ((1,0,1),24), ((2,0,0),47), ((1,1,0),59), ((1,1,1),64)],
    [((1,0,0),1), ((1,0,1),25), ((2,0,0),48), ((1,1,0),60), ((1,1,1),65), ((0,2,0),73)],
    [((1,0,0),1), ((1,0,1),26), ((2,0,0),49), ((1,1,0),60), ((1,1,1),66), ((0,2,0),73), ((1,2,0),74)],
    [((1,0,0),2), ((1,0,1),27), ((2,0,0),50), ((1,1,0),61), ((1,1,1),67), ((0,2,0),73), ((0,2,1),74)],
    [((1,0,0),2), ((1,0,1),28), ((2,0,0),51), ((1,1,0),61), ((1,1,1),68), ((0,2,0),73), ((0,2,1),75), ((1,2,0),76)],
    [((1,0,0),2), ((1,0,1),28), ((2,0,0),52), ((1,1,0),61), ((1,1,1),68), ((0,2,0),73), ((0,2,1),75), ((1,2,0),76), ((1,2,1),77)],
    [((1,0,0),3), ((1,0,1),29), ((2,0,0),53), ((1,1,0),62), ((1,1,1),69), ((0,2,0),73), ((0,2,1),74), ((0,2,2),76)],
    [((1,0,0),3), ((1,0,1),30), ((2,0,0),54), ((1,1,0),62), ((1,1,1),70), ((0,2,0),73), ((0,2,1),75), ((0,2,2),77), ((1,2,0),79)],
    [((1,0,0),3), ((1,0,1),30), ((2,0,0),55), ((1,1,0),62), ((1,1,1),70), ((0,2,0),73), ((0,2,1),75), ((0,2,2),78), ((1,2,0),79), ((1,2,1),80)],
    [((1,0,0),4), ((1,0,1),31), ((2,0,0),56), ((1,1,0),63), ((1,1,1),71), ((0,2,0),73), ((0,2,1),74), ((0,2,2),76), ((0,2,3),79)],
    [((1,0,0),4), ((1,0,1),32), ((2,0,0),57), ((1,1,0),63), ((1,1,1),72), ((0,2,0),73), ((0,2,1),75), ((0,2,2),77), ((0,2,3),80), ((1,2,0),82)],
    [((1,0,0),4), ((1,0,1),32), ((2,0,0),58), ((1,1,0),63), ((1,1,1),72), ((0,2,0),73), ((0,2,1),75), ((0,2,2),78), ((0,2,3),81), ((1,2,0),82), ((1,2,1),83)],
    [((1,0,0),0), ((1,0,1),19), ((2,0,0),33), ((2,0,1),59)],
    [((1,0,0),1), ((1,0,1),20), ((2,0,0),34), ((2,0,1),60), ((0,2,0),85)],
    [((1,0,0),2), ((1,0,1),21), ((2,0,0),35), ((2,0,1),61), ((0,2,0),85), ((0,2,1),86)],
    [((1,0,0),3), ((1,0,1),22), ((2,0,0),36), ((2,0,1),62), ((0,2,0),85), ((0,2,1),86), ((0,2,2),87)],
    [((1,0,0),4), ((1,0,1),23), ((2,0,0),37), ((2,0,1),63), ((0,2,0),85), ((0,2,1),86), ((0,2,2),87), ((0,2,3),88)],
    [((1,0,0),0), ((1,0,1),24), ((2,0,0),38), ((2,0,1),64), ((1,1,0),85)],
    [((1,0,0),1), ((1,0,1),25), ((2,0,0),39), ((2,0,1),65), ((1,1,0),86), ((0,2,0),90)],
    [((1,0,0),1), ((1,0,1),26), ((2,0,0),40), ((2,0,1),66), ((1,1,0),86), ((0,2,0),90), ((1,2,0),91)],
    [((1,0,0),2), ((1,0,1),27), ((2,0,0),41), ((2,0,1),67), ((1,1,0),87), ((0,2,0),90), ((0,2,1),91)],
    [((1,0,0),2), ((1,0,1),28), ((2,0,0),42), ((2,0,1),68), ((1,1,0),87), ((0,2,0),90), ((0,2,1),92), ((1,2,0),93)],
    [((1,0,0),3), ((1,0,1),29), ((2,0,0),43), ((2,0,1),69), ((1,1,0),88), ((0,2,0),90), ((0,2,1),91), ((0,2,2),93)],
    [((1,0,0),3), ((1,0,1),30), ((2,0,0),44), ((2,0,1),70), ((1,1,0),88), ((0,2,0),90), ((0,2,1),92), ((0,2,2),94), ((1,2,0),95)],
    [((1,0,0),4), ((1,0,1),31), ((2,0,0),45), ((2,0,1),71), ((1,1,0),89), ((0,2,0),90), ((0,2,1),91), ((0,2,2),93), ((0,2,3),95)],
    [((1,0,0),4), ((1,0,1),32), ((2,0,0),46), ((2,0,1),72), ((1,1,0),89), ((0,2,0),90), ((0,2,1),92), ((0,2,2),94), ((0,2,3),96), ((1,2,0),97)],
    [((1,0,0),0), ((1,0,1),24), ((2,0,0),47), ((2,0,1),73), ((1,1,0),85), ((1,1,1),90)],
    [((1,0,0),1), ((1,0,1),25), ((2,0,0),48), ((2,0,1),74), ((1,1,0),86), ((1,1,1),91), ((0,2,0),99)],
    [((1,0,0),1), ((1,0,1),26), ((2,0,0),49), ((2,0,1),75), ((1,1,0),86), ((1,1,1),92), ((0,2,0),99), ((1,2,0),100)],
    [((1,0,0),2), ((1,0,1),27), ((2,0,0),50), ((2,0,1),76), ((1,1,0),87), ((1,1,1),93), ((0,2,0),99), ((0,2,1),100)],
    [((1,0,0),2), ((1,0,1),28), ((2,0,0),51), ((2,0,1),77), ((1,1,0),87), ((1,1,1),94), ((0,2,0),99), ((0,2,1),101), ((1,2,0),102)],
    [((1,0,0),2), ((1,0,1),28), ((2,0,0),52), ((2,0,1),78), ((1,1,0),87), ((1,1,1),94), ((0,2,0),99), ((0,2,1),101), ((1,2,0),102), ((1,2,1),103)],
    [((1,0,0),3), ((1,0,1),29), ((2,0,0),53), ((2,0,1),79), ((1,1,0),88), ((1,1,1),95), ((0,2,0),99), ((0,2,1),100), ((0,2,2),102)],
    [((1,0,0),3), ((1,0,1),30), ((2,0,0),54), ((2,0,1),80), ((1,1,0),88), ((1,1,1),96), ((0,2,0),99), ((0,2,1),101), ((0,2,2),103), ((1,2,0),105)],
    [((1,0,0),3), ((1,0,1),30), ((2,0,0),55), ((2,0,1),81), ((1,1,0),88), ((1,1,1),96), ((0,2,0),99), ((0,2,1),101), ((0,2,2),104), ((1,2,0),105), ((1,2,1),106)],
    [((1,0,0),4), ((1,0,1),31), ((2,0,0),56), ((2,0,1),82), ((1,1,0),89), ((1,1,1),97), ((0,2,0),99), ((0,2,1),100), ((0,2,2),102), ((0,2,3),105)],
    [((1,0,0),4), ((1,0,1),32), ((2,0,0),57), ((2,0,1),83), ((1,1,0),89), ((1,1,1),98), ((0,2,0),99), ((0,2,1),101), ((0,2,2),103), ((0,2,3),106), ((1,2,0),108)],
    [((1,0,0),4), ((1,0,1),32), ((2,0,0),58), ((2,0,1),84), ((1,1,0),89), ((1,1,1),98), ((0,2,0),99), ((0,2,1),101), ((0,2,2),104), ((0,2,3),107), ((1,2,0),108), ((1,2,1),109)]]
  let data : List (List ℕ) := [
    [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
    [34, 35, 35, 35, 35, 65, 68, 68, 68, 68, 67, 65, 69, 65, 69, 65, 69, 65, 69, 132, 129, 129, 129, 129, 129, 130, 132, 130, 132, 130, 132, 130, 132, 129, 130, 130, 130, 130, 132, 129, 134, 129, 134, 129, 134, 129, 134, 132, 129, 134, 129, 134, 134, 129, 134, 134, 129, 134, 134, 67, 65, 65, 65, 65, 65, 68, 69, 68, 69, 68, 69, 68, 69, 65, 68, 69, 68, 69, 69, 68, 69, 69, 68, 69, 69, 261, 257, 257, 257, 257, 257, 261, 258, 261, 258, 261, 258, 261, 258, 257, 261, 258, 261, 258, 258, 261, 258, 258, 261, 258, 258],
    [34, 65, 67, 67, 67, 32, 162, 164, 164, 164, 99, 32, 293, 32, 290, 32, 290, 32, 290, 193, 64, 64, 64, 64, 64, 99, 196, 100, 193, 100, 193, 100, 193, 64, 99, 101, 101, 101, 193, 64, 580, 64, 582, 64, 582, 64, 582, 196, 64, 582, 64, 577, 583, 64, 577, 583, 64, 577, 583, 99, 32, 32, 32, 32, 32, 162, 291, 165, 290, 165, 290, 165, 290, 32, 164, 290, 162, 293, 294, 162, 293, 294, 162, 293, 294, 389, 128, 128, 128, 128, 128, 389, 162, 385, 164, 385, 164, 385, 164, 128, 386, 165, 389, 162, 168, 389, 162, 168, 389, 162, 168],
    [34, 32, 99, 100, 100, 0, 99, 193, 197, 197, 99, 0, 385, 0, 162, 0, 166, 0, 166, 96, 32, 32, 32, 32, 32, 99, 228, 162, 96, 165, 96, 165, 96, 32, 100, 290, 291, 291, 96, 32, 418, 32, 806, 32, 807, 32, 807, 228, 32, 803, 32, 288, 1317, 32, 288, 1314, 32, 288, 1314, 99, 0, 0, 0, 0, 0, 100, 193, 321, 162, 323, 165, 323, 165, 0, 193, 162, 100, 385, 646, 102, 391, 641, 102, 391, 641, 449, 64, 64, 64, 64, 64, 449, 99, 192, 193, 192, 198, 192, 198, 64, 228, 321, 449, 100, 2120, 455, 99, 2117, 455, 99, 2117],
    [34, 0, 99, 164, 165, 0, 99, 96, 357, 358, 99, 0, 192, 0, 100, 0, 577, 0, 583, 32, 0, 0, 0, 0, 0, 99, 228, 100, 32, 321, 32, 326, 32, 0, 162, 164, 193, 199, 32, 0, 228, 0, 897, 0, 1410, 0, 1416, 228, 0, 449, 0, 128, 898, 0, 128, 678, 0, 128, 681, 99, 0, 0, 0, 0, 0, 162, 96, 160, 100, 229, 321, 228, 323, 0, 96, 99, 162, 192, 833, 547, 1221, 320, 551, 1217, 320, 224, 32, 32, 32, 32, 32, 224, 99, 96, 96, 96, 614, 96, 612, 32, 228, 160, 224, 162, 3108, 1253, 99, 1314, 1256, 102, 1315],
    [34, 0, 99, 193, 325, 0, 99, 32, 418, 676, 99, 0, 96, 0, 162, 0, 288, 0, 1319, 0, 0, 0, 0, 0, 0, 99, 228, 162, 0, 160, 0, 676, 0, 0, 100, 193, 96, 1123, 0, 0, 229, 0, 448, 0, 740, 0, 2753, 228, 0, 224, 0, 64, 485, 0, 64, 835, 0, 64, 4422, 99, 0, 0, 0, 0, 0, 100, 32, 64, 162, 355, 160, 230, 228, 0, 32, 99, 100, 96, 416, 325, 870, 160, 1281, 608, 160, 96, 0, 0, 0, 0, 0, 96, 99, 32, 32, 32, 802, 32, 422, 0, 228, 64, 96, 100, 1665, 867, 101, 676, 2662, 546, 711],
    [34, 0, 99, 96, 421, 0, 99, 0, 228, 449, 99, 0, 32, 0, 100, 0, 128, 0, 1666, 0, 0, 0, 0, 0, 0, 99, 228, 100, 0, 64, 0, 449, 0, 0, 162, 96, 32, 611, 0, 0, 355, 0, 224, 0, 485, 0, 1376, 228, 0, 96, 0, 32, 485, 0, 32, 486, 0, 32, 2728, 99, 0, 0, 0, 0, 0, 162, 0, 32, 100, 228, 64, 611, 230, 0, 0, 99, 162, 32, 192, 421, 930, 64, 640, 288, 64, 32, 0, 0, 0, 0, 0, 32, 101, 0, 0, 0, 418, 0, 705, 0, 228, 32, 32, 162, 832, 486, 291, 449, 1826, 294, 1379],
    [34, 0, 99, 32, 449, 0, 99, 0, 228, 224, 99, 0, 0, 0, 162, 0, 64, 0, 870, 0, 0, 0, 0, 0, 0, 99, 228, 162, 0, 32, 0, 224, 0, 0, 100, 32, 0, 355, 0, 0, 229, 0, 96, 0, 486, 0, 672, 228, 0, 32, 0, 0, 485, 0, 0, 743, 0, 0, 3400, 99, 0, 0, 0, 0, 0, 100, 0, 0, 162, 229, 32, 355, 612, 0, 0, 99, 100, 0, 96, 449, 485, 32, 320, 128, 32, 0, 0, 0, 0, 0, 0, 0, 290, 0, 0, 0, 228, 0, 352, 0, 228, 0, 0, 100, 416, 742, 193, 224, 930, 646, 740],
    [34, 0, 99, 0, 224, 0, 99, 0, 228, 96, 99, 0, 0, 0, 100, 0, 32, 0, 930, 0, 0, 0, 0, 0, 0, 99, 228, 100, 0, 0, 0, 96, 0, 0, 162, 0, 0, 228, 0, 0, 355, 0, 32, 0, 740, 0, 320, 228, 0, 0, 0, 0, 485, 0, 0, 1379, 0, 0, 3752, 99, 0, 0, 0, 0, 0, 162, 0, 0, 100, 355, 0, 228, 418, 0, 0, 99, 162, 0, 32, 224, 485, 0, 160, 64, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 0, 0, 229, 0, 160, 0, 228, 0, 0, 162, 192, 867, 96, 96, 485, 833, 486],
    [34, 0, 99, 0, 96, 0, 99, 0, 228, 32, 99, 0, 0, 0, 162, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 99, 228, 162, 0, 0, 0, 32, 0, 0, 100, 0, 0, 229, 0, 0, 229, 0, 0, 0, 486, 0, 160, 228, 0, 0, 0, 0, 485, 0, 0, 743, 0, 0, 3905, 99, 0, 0, 0, 0, 0, 100, 0, 0, 162, 229, 0, 230, 228, 0, 0, 99, 100, 0, 0, 96, 485, 0, 64, 32, 0, 0, 0, 0, 0, 0, 0, 0, 99, 0, 0, 0, 357, 0, 64, 0, 228, 0, 0, 100, 96, 485, 32, 32, 486, 416, 740],
    [34, 0, 99, 0, 32, 0, 99, 0, 228, 0, 99, 0, 0, 0, 100, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 99, 228, 100, 0, 0, 0, 0, 0, 0, 162, 0, 0, 355, 0, 0, 355, 0, 0, 0, 740, 0, 64, 228, 0, 0, 0, 0, 485, 0, 0, 1379, 0, 0, 1952, 99, 0, 0, 0, 0, 0, 162, 0, 0, 100, 355, 0, 612, 229, 0, 0, 99, 162, 0, 0, 32, 485, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 101, 0, 0, 0, 418, 0, 32, 0, 228, 0, 0, 162, 32, 485, 0, 0, 742, 192, 485],
    [34, 0, 99, 0, 0, 0, 99, 0, 228, 0, 99, 0, 0, 0, 162, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 99, 228, 162, 0, 0, 0, 0, 0, 0, 100, 0, 0, 229, 0, 0, 229, 0, 0, 0, 486, 0, 32, 228, 0, 0, 0, 0, 485, 0, 0, 743, 0, 0, 960, 99, 0, 0, 0, 0, 0, 100, 0, 0, 162, 229, 0, 418, 355, 0, 0, 99, 100, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 290, 0, 0, 0, 228, 0, 0, 0, 228, 0, 0, 100, 0, 485, 0, 0, 867, 96, 485],
    [34, 0, 99, 0, 0, 0, 99, 0, 228, 0, 99, 0, 0, 0, 100, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 99, 228, 100, 0, 0, 0, 0, 0, 0, 162, 0, 0, 355, 0, 0, 355, 0, 0, 0, 740, 0, 0, 228, 0, 0, 0, 0, 485, 0, 0, 1379, 0, 0, 480, 99, 0, 0, 0, 0, 0, 162, 0, 0, 100, 355, 0, 228, 229, 0, 0, 99, 162, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 0, 0, 229, 0, 0, 0, 228, 0, 0, 162, 0, 485, 0, 0, 486, 32, 485],
    [34, 0, 99, 0, 0, 0, 99, 0, 228, 0, 99, 0, 0, 0, 162, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 99, 228, 162, 0, 0, 0, 0, 0, 0, 100, 0, 0, 229, 0, 0, 229, 0, 0, 0, 486, 0, 0, 228, 0, 0, 0, 0, 485, 0, 0, 743, 0, 0, 224, 99, 0, 0, 0, 0, 0, 100, 0, 0, 162, 229, 0, 230, 355, 0, 0, 99, 100, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 99, 0, 0, 0, 357, 0, 0, 0, 228, 0, 0, 100, 0, 485, 0, 0, 742, 0, 485],
    [34, 0, 99, 0, 0, 0, 99, 0, 228, 0, 99, 0, 0, 0, 100, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 99, 228, 100, 0, 0, 0, 0, 0, 0, 162, 0, 0, 355, 0, 0, 355, 0, 0, 0, 740, 0, 0, 228, 0, 0, 0, 0, 485, 0, 0, 1379, 0, 0, 96, 99, 0, 0, 0, 0, 0, 162, 0, 0, 100, 355, 0, 612, 229, 0, 0, 99, 162, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 101, 0, 0, 0, 418, 0, 0, 0, 228, 0, 0, 162, 0, 485, 0, 0, 867, 0, 485],
    [34, 0, 99, 0, 0, 0, 99, 0, 228, 0, 99, 0, 0, 0, 162, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 99, 228, 162, 0, 0, 0, 0, 0, 0, 100, 0, 0, 229, 0, 0, 229, 0, 0, 0, 486, 0, 0, 228, 0, 0, 0, 0, 485, 0, 0, 743, 0, 0, 32, 99, 0, 0, 0, 0, 0, 100, 0, 0, 162, 229, 0, 418, 355, 0, 0, 99, 100, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 290, 0, 0, 0, 228, 0, 0, 0, 228, 0, 0, 100, 0, 485, 0, 0, 486, 0, 485],
    [34, 0, 99, 0, 0, 0, 99, 0, 228, 0, 99, 0, 0, 0, 100, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 99, 228, 100, 0, 0, 0, 0, 0, 0, 162, 0, 0, 355, 0, 0, 355, 0, 0, 0, 740, 0, 0, 228, 0, 0, 0, 0, 485, 0, 0, 1379, 0, 0, 0, 99, 0, 0, 0, 0, 0, 162, 0, 0, 100, 355, 0, 228, 229, 0, 0, 99, 162, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 0, 0, 229, 0, 0, 0, 228, 0, 0, 162, 0, 485, 0, 0, 742, 0, 485],
    [34, 0, 99, 0, 0, 0, 99, 0, 228, 0, 99, 0, 0, 0, 162, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 99, 228, 162, 0, 0, 0, 0, 0, 0, 100, 0, 0, 229, 0, 0, 229, 0, 0, 0, 486, 0, 0, 228, 0, 0, 0, 0, 485, 0, 0, 743, 0, 0, 0, 99, 0, 0, 0, 0, 0, 100, 0, 0, 162, 229, 0, 230, 355, 0, 0, 99, 100, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 99, 0, 0, 0, 357, 0, 0, 0, 228, 0, 0, 100, 0, 485, 0, 0, 867, 0, 485],
    [34, 0, 99, 0, 0, 0, 99, 0, 228, 0, 99, 0, 0, 0, 100, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 99, 228, 100, 0, 0, 0, 0, 0, 0, 162, 0, 0, 355, 0, 0, 355, 0, 0, 0, 740, 0, 0, 228, 0, 0, 0, 0, 485, 0, 0, 1379, 0, 0, 0, 99, 0, 0, 0, 0, 0, 162, 0, 0, 100, 355, 0, 612, 229, 0, 0, 99, 162, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 101, 0, 0, 0, 418, 0, 0, 0, 228, 0, 0, 162, 0, 485, 0, 0, 486, 0, 485],
    [34, 0, 99, 0, 0, 0, 99, 0, 228, 0, 99, 0, 0, 0, 162, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 99, 228, 162, 0, 0, 0, 0, 0, 0, 100, 0, 0, 229, 0, 0, 229, 0, 0, 0, 486, 0, 0, 228, 0, 0, 0, 0, 485, 0, 0, 743, 0, 0, 0, 99, 0, 0, 0, 0, 0, 100, 0, 0, 162, 229, 0, 418, 355, 0, 0, 99, 100, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 290, 0, 0, 0, 228, 0, 0, 0, 228, 0, 0, 100, 0, 485, 0, 0, 742, 0, 485],
    [34, 0, 99, 0, 0, 0, 99, 0, 228, 0, 99, 0, 0, 0, 100, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 99, 228, 100, 0, 0, 0, 0, 0, 0, 162, 0, 0, 355, 0, 0, 355, 0, 0, 0, 740, 0, 0, 228, 0, 0, 0, 0, 485, 0, 0, 1379, 0, 0, 0, 99, 0, 0, 0, 0, 0, 162, 0, 0, 100, 355, 0, 228, 229, 0, 0, 99, 162, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 0, 0, 229, 0, 0, 0, 228, 0, 0, 162, 0, 485, 0, 0, 867, 0, 485],
    [34, 0, 99, 0, 0, 0, 99, 0, 228, 0, 99, 0, 0, 0, 162, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 99, 228, 162, 0, 0, 0, 0, 0, 0, 100, 0, 0, 229, 0, 0, 229, 0, 0, 0, 486, 0, 0, 228, 0, 0, 0, 0, 485, 0, 0, 743, 0, 0, 0, 99, 0, 0, 0, 0, 0, 100, 0, 0, 162, 229, 0, 230, 355, 0, 0, 99, 100, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 99, 0, 0, 0, 357, 0, 0, 0, 228, 0, 0, 100, 0, 485, 0, 0, 486, 0, 485],
    [34, 0, 99, 0, 0, 0, 99, 0, 228, 0, 99, 0, 0, 0, 100, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 99, 228, 100, 0, 0, 0, 0, 0, 0, 162, 0, 0, 355, 0, 0, 355, 0, 0, 0, 740, 0, 0, 228, 0, 0, 0, 0, 485, 0, 0, 1379, 0, 0, 0, 99, 0, 0, 0, 0, 0, 162, 0, 0, 100, 355, 0, 612, 229, 0, 0, 99, 162, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 101, 0, 0, 0, 418, 0, 0, 0, 228, 0, 0, 162, 0, 485, 0, 0, 742, 0, 485],
    [34, 0, 99, 0, 0, 0, 99, 0, 228, 0, 99, 0, 0, 0, 162, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 99, 228, 162, 0, 0, 0, 0, 0, 0, 100, 0, 0, 229, 0, 0, 229, 0, 0, 0, 486, 0, 0, 228, 0, 0, 0, 0, 485, 0, 0, 743, 0, 0, 0, 99, 0, 0, 0, 0, 0, 100, 0, 0, 162, 229, 0, 418, 355, 0, 0, 99, 100, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 290, 0, 0, 0, 228, 0, 0, 0, 228, 0, 0, 100, 0, 485, 0, 0, 867, 0, 485],
    [34, 0, 99, 0, 0, 0, 99, 0, 228, 0, 99, 0, 0, 0, 100, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 99, 228, 100, 0, 0, 0, 0, 0, 0, 162, 0, 0, 355, 0, 0, 355, 0, 0, 0, 740, 0, 0, 228, 0, 0, 0, 0, 485, 0, 0, 1379, 0, 0, 0, 99, 0, 0, 0, 0, 0, 162, 0, 0, 100, 355, 0, 228, 229, 0, 0, 99, 162, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 0, 0, 229, 0, 0, 0, 228, 0, 0, 162, 0, 485, 0, 0, 486, 0, 485],
    [34, 0, 99, 0, 0, 0, 99, 0, 228, 0, 99, 0, 0, 0, 162, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 99, 228, 162, 0, 0, 0, 0, 0, 0, 100, 0, 0, 229, 0, 0, 229, 0, 0, 0, 486, 0, 0, 228, 0, 0, 0, 0, 485, 0, 0, 743, 0, 0, 0, 99, 0, 0, 0, 0, 0, 100, 0, 0, 162, 229, 0, 230, 355, 0, 0, 99, 100, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 99, 0, 0, 0, 357, 0, 0, 0, 228, 0, 0, 100, 0, 485, 0, 0, 742, 0, 485],
    [34, 0, 99, 0, 0, 0, 99, 0, 228, 0, 99, 0, 0, 0, 100, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 99, 228, 100, 0, 0, 0, 0, 0, 0, 162, 0, 0, 355, 0, 0, 355, 0, 0, 0, 740, 0, 0, 228, 0, 0, 0, 0, 485, 0, 0, 1379, 0, 0, 0, 99, 0, 0, 0, 0, 0, 162, 0, 0, 100, 355, 0, 612, 229, 0, 0, 99, 162, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 101, 0, 0, 0, 418, 0, 0, 0, 228, 0, 0, 162, 0, 485, 0, 0, 867, 0, 485],
    [34, 0, 99, 0, 0, 0, 99, 0, 228, 0, 99, 0, 0, 0, 162, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 99, 228, 162, 0, 0, 0, 0, 0, 0, 100, 0, 0, 229, 0, 0, 229, 0, 0, 0, 486, 0, 0, 228, 0, 0, 0, 0, 485, 0, 0, 743, 0, 0, 0, 99, 0, 0, 0, 0, 0, 100, 0, 0, 162, 229, 0, 418, 355, 0, 0, 99, 100, 0, 0, 0, 485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 290, 0, 0, 0, 228, 0, 0, 0, 228, 0, 0, 100, 0, 485, 0, 0, 486, 0, 485]]
  let E := fun i => edges.getD i []
  let F := fun i t => ((data.getD t []).getD i 0) % 32
  let Q := fun i t => ((data.getD t []).getD i 0) / 32
  let P := fun i : ℕ => (1348859466919572622864529301192769:ℕ).testBit i
  let S := fun i => {c : Cell | (c.1 = 0 ∧ c.2.1 ≤ 1) ∨ ∃ j, (c,j) ∈ E i}
  let t := fun n : ℕ => if n < 28 then n else 16 + (n-16)%12
  let jump := fun k : ℕ => if k = 27 then 16 else k+1
  have edge := ladder_edges 111 E (by decide +kernel)
  have time (n : ℕ) : t n < 28 ∧ t (n+1) = jump (t n) ∧
      (t n = n ∨ (4 ≤ t n ∧ 4 ≤ n ∧ 0 < t n ∧ 0 < n)) := by
    dsimp only [t,jump]
    split_ifs <;> omega
  have out := ladder_period 111 28 9 4 S E (fun _ _ _ => Iff.rfl) edge
    (by decide +kernel) t jump rfl time (by decide +kernel) F Q P
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hl := (out 110 (by decide)).mpr (by decide +kernel)
  have eq : chomp (chomp (chomp Set.univ (2,1,0)) (1,0,2)) (0,2,4) = S 110 := by
    have top : E 110 = [((1,0,0),4), ((1,0,1),32), ((2,0,0),58), ((2,0,1),84), ((1,1,0),89), ((1,1,1),98), ((0,2,0),99), ((0,2,1),101), ((0,2,2),104), ((0,2,3),107), ((1,2,0),108), ((1,2,1),109)] := by decide +kernel
    ext ⟨i,j,k⟩
    change _ ↔ ((i = 0 ∧ j ≤ 1) ∨ ∃ r, (((i,j,k) : Cell),r) ∈ E 110)
    rw [top]
    fin_cases i <;> fin_cases j <;> simp [chomp,exists_or] <;> omega
  rwa [eq]

-- Credit for the reflection lemma: @bigdegenenergy.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/mo-226124.R2.lean#L32-L48 (via LTS Wiki)
lemma wins_swap {S : Set Cell} (h : Wins S) :
    Wins {p : Cell | (p.2.1, p.1, p.2.2) ∈ S} := by
  induction h with
  | @move S c hc hne _ ih =>
    refine Wins.move (c.2.1, c.1, c.2.2) hc ?_ ?_
    · intro e
      apply hne
      simpa using (congrArg (fun p : Cell => (p.2.1, p.1, p.2.2)) e)
    · intro d hd hdne
      have hd' : (d.2.1, d.1, d.2.2) ∈ chomp S c := by
        change d ∈ {p : Cell | (p.2.1, p.1, p.2.2) ∈ chomp S c}
        rwa [OMA.R_mo_226124_R2.swap_chomp]
      have hn' : (d.2.1, d.1, d.2.2) ≠ ((0, 0, 0) : Cell) := by
        intro e
        apply hdne
        simpa using (congrArg (fun p : Cell => (p.2.1, p.1, p.2.2)) e)
      simpa only [OMA.R_mo_226124_R2.swap_chomp] using ih _ hd' hn'
lemma inner_pair :
    ¬ Wins (chomp (chomp (chomp Set.univ (1,2,0)) (0,1,2)) (2,0,4)) := by
  intro hw
  apply rotated_pair
  simpa only [OMA.R_mo_226124_R2.swap_chomp, Set.mem_ofPred_eq, Set.mem_univ,
    Set.ofPred_true] using wins_swap hw

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_mo_226124_R2.H2 := by
  intro finite inner outer
  let S := chomp Set.univ (1,2,0)
  have ax (n : ℕ) : ((0,0,n) : Cell) ∈ S := by simp [S,chomp]
  obtain ⟨p1,_,p2,p2',p3,p4,p5,p5',p5'',p5'''⟩ := small_pairs
  have caps (n : ℕ) (hn : 0 < n) : Wins (chomp S (0,0,n)) := by
    by_cases big : 5 < n
    · obtain ⟨d,hd,hs,ht⟩ := finite n big
      exact transversal _ d hd (side_ne hs) ht
    rw [wins_iff]
    interval_cases n
    · exact ⟨(1,1,0),by simp [S,chomp],by decide,p1⟩
    · exact ⟨(0,1,1),by simp [S,chomp],by decide,p2⟩
    · exact ⟨(1,0,2),by simp [S,chomp],by decide,p3⟩
    · exact ⟨(1,1,1),by simp [S,chomp],by decide,p4⟩
    · exact ⟨(2,1,0),by simp [S,chomp],by decide,p5'''⟩
  intro d hd hn h10 h01 h02 h20
  change Wins (chomp S d)
  by_cases hs : d.1 ≠ 0 ∨ d.2.1 ≠ 0
  case neg =>
    obtain ⟨i,j,k⟩ := d
    simp at hs
    obtain ⟨rfl,rfl⟩ := hs
    exact caps k (by simp at hn; omega)
  by_contra hl
  have live (n : ℕ) (h : d.2.2 < n) : Wins (chomp (chomp S d) (0,0,n)) :=
    replies_win hl (keep_axis ax hs n) (by simp [show n ≠ 0 by omega])
  have skip (c : Cell) (n : ℕ) (h : c.2.2 < n) (p : ¬ Wins (chomp (chomp S (0,0,n)) c)) :
      d ≠ c := by
    rintro rfl
    rw [bites_commute] at p
    exact p (live n h)
  have u := skip (1,1,0) 1 (by decide) p1
  have v := skip (0,1,1) 2 (by decide) p2
  have w := skip (1,0,1) 2 (by decide) p2'
  have x := skip (1,0,2) 3 (by decide) p3
  have y := skip (1,1,1) 4 (by decide) p4
  have l := skip (0,1,3) 5 (by decide) p5
  have m := skip (1,1,2) 5 (by decide) p5'
  have o := skip (2,0,1) 5 (by decide) p5''
  have r := skip (2,1,0) 5 (by decide) p5'''
  have a : d ≠ (0,2,1) := by
    rintro rfl
    exact special_pair (replies_win hl (c := (1,0,2)) (by simp [S,chomp]) (by decide))
  have b : d ≠ (0,1,2) := by
    rintro rfl
    exact inner_pair (replies_win hl (c := (2,0,4)) (by simp [S,chomp]) (by decide))
  apply hl
  apply table_wins ax hs
  have cases' : (d.1.val + d.2.1.val = 1 ∧ 3 ≤ d.2.2) ∨
      (2 ≤ d.1.val + d.2.1.val ∧ (d = (2,1,1) ∨ 2 ≤ d.2.2)) := by
    obtain ⟨i,j,k⟩ := d
    change _ ∈ chomp Set.univ (1,2,0) at hd
    fin_cases i <;> fin_cases j <;>
      simp [chomp] at hs hd hn h10 h01 h02 h20 u v w x y l m o r a b ⊢ <;> omega
  rcases cases' with ⟨h,hk⟩|⟨h,hk⟩
  · exact inner d hd h hk l live
  · exact outer d hd h hk m live

end OMA.R_mo_226124_R2_H2_R1

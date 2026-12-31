import OMAReductions.R_oeis_a290735_R3_H2_R1

-- Credit: @ordinarybob
-- Earlier proof in PR #390926. The two moves were specified in reduction #390045.
-- Independent shorter proof by @lania980 with OpenAI Codex (GPT-6).
-- The original matching model is from PR #364575.

open Finset

namespace OMA.P_oeis_a290735_R3_H2_R1_H1

abbrev Vertex := ℕ × ℕ × Finset ℕ

def Valid (n : ℕ) (x : Vertex) : Prop :=
  x.1 ≤ x.2.1 ∧ x.2.2 ⊆ Ico x.1 x.2.1 ∧
    x.2.1 + (∑ i ∈ x.2.2, (2*i+1)) = n

def Near (x y : Vertex) : Prop :=
  (x.2.2 \ y.2.2).card + (y.2.2 \ x.2.2).card ≤ 3

def Good (n : ℕ) (x y : Vertex) : Prop :=
  Valid n y ∧ y.1 = x.1 ∧ Near x y ∧
    (x.2.2.card = y.2.2.card + 1 ∨ y.2.2.card = x.2.2.card + 1)

def pivot (k : ℕ) : ℕ := k + 1 + (3 - k % 3) % 3

def jump (k : ℕ) : ℕ := (2*pivot k+1)/3

def Thin (x : Vertex) : Prop :=
  x.1 ∉ x.2.2 ∧ x.2.1 < (insert x.1 x.2.2).sup Nat.succ + (2*x.1+1)

def LeftOver (x : Vertex) : Prop :=
  let S := x.2.2
  let b := pivot x.1
  let p := S.sup id
  if b ∈ S then p ≤ b else p ≤ max b ((S.erase p).sup id) + jump x.1

def flipA (x : Vertex) : Vertex :=
  let k := x.1
  let t := x.2.1
  let S := x.2.2
  if k ∈ S then (k, t+(2*k+1), S.erase k)
  else (k, t-(2*k+1), insert k S)

def flipB (x : Vertex) : Vertex :=
  let k := x.1
  let t := x.2.1
  let S := x.2.2
  let b := pivot k
  let d := jump k
  let p := S.sup id
  if b ∈ S then (k, t+d, insert (p+d) ((S.erase p).erase b))
  else (k, t-d, insert b (insert (p-d) (S.erase p)))

private lemma a_near (k t u : ℕ) (S : Finset ℕ) :
    Near (k,t,S) (k,u,insert k S) ∧ Near (k,t,insert k S) (k,u,S) := by
  have h₁ : S \ insert k S = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert _ _)
  have h₂ : (insert k S \ S).card ≤ 1 := by
    have h : insert k S \ S ⊆ {k} := by
      intro i hi
      rw [mem_singleton]
      obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
      exact (mem_insert.mp hi).resolve_right hn
    simpa using card_le_card h
  simp only [Near, h₁, card_empty]
  omega

theorem first_rule {n : ℕ} {x : Vertex} (hv : Valid n x) (ht : ¬ Thin x) :
    Good n x (flipA x) ∧ ¬ Thin (flipA x) ∧ flipA (flipA x) = x := by
  rcases x with ⟨k, t, S⟩
  simp only [Valid, Thin] at hv ht
  obtain ⟨hkt, hs, hn⟩ := hv
  by_cases hk : k ∈ S
  · have hf : flipA (k,t,S) = (k,t+(2*k+1),S.erase k) := by simp [flipA, hk]
    rw [hf]
    have hu : S.sup Nat.succ ≤ t := Finset.sup_le fun i hi => (mem_Ico.mp (hs hi)).2
    have hd := sum_erase_add S (fun i : ℕ => 2*i+1) hk
    refine ⟨⟨⟨hkt.trans (Nat.le_add_right _ _), ?_, ?_⟩, rfl, ?_, Or.inl (card_erase_add_one hk).symm⟩, ?_, ?_⟩
    · intro i hi
      obtain ⟨h1,h2⟩ := mem_Ico.mp (hs (mem_of_mem_erase hi))
      exact mem_Ico.mpr ⟨h1, by change i < t+(2*k+1); omega⟩
    · change t+(2*k+1) + (∑ i ∈ S.erase k, (2*i+1)) = n
      omega
    · simpa only [insert_erase hk] using (a_near k t (t+(2*k+1)) (S.erase k)).2
    · simp only [Thin, insert_erase hk]
      exact fun h => (Nat.not_lt_of_ge (Nat.add_le_add_right hu _)) h.2
    · simp [flipA, insert_erase hk]
  · have hf : flipA (k,t,S) = (k,t-(2*k+1),insert k S) := by simp [flipA, hk]
    rw [hf]
    have hu : (insert k S).sup Nat.succ + (2*k+1) ≤ t :=
      Nat.le_of_not_lt fun h => ht ⟨hk, h⟩
    have ha : ∀ i ∈ insert k S, i < t-(2*k+1) := by
      intro i hi
      have hi' : i+1 ≤ (insert k S).sup Nat.succ := Finset.le_sup (f := Nat.succ) hi
      omega
    have hk' := ha k (mem_insert_self k S)
    refine ⟨⟨⟨hk'.le, ?_, ?_⟩, rfl, (a_near k t (t-(2*k+1)) S).1,
      Or.inr (card_insert_of_notMem hk)⟩, ?_, ?_⟩
    · intro i hi
      refine mem_Ico.mpr ⟨?_, ha i hi⟩
      rcases mem_insert.mp hi with rfl | h
      · exact le_rfl
      · exact (mem_Ico.mp (hs h)).1
    · change t-(2*k+1) + (∑ i ∈ insert k S, (2*i+1)) = n
      rw [sum_insert hk]
      omega
    · simp [Thin]
    · have he : 2*k+1 ≤ t := by omega
      simp [flipA, erase_insert hk, Nat.sub_add_cancel he]

private theorem b_arith (k : ℕ) :
    k < pivot k ∧ 0 < jump k ∧ 3 * jump k = 2 * pivot k + 1 := by
  unfold jump pivot
  omega

private theorem b_top {S : Finset ℕ} (h : 0 < S.sup id) : S.sup id ∈ S := by
  have hs : S.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    subst S
    simp at h
  simpa using (Finset.sup_mem_of_nonempty (f := id) hs)

private theorem b_below {S R : Finset ℕ} (h : 0 < S.sup id)
    (hR : R ⊆ S.erase (S.sup id)) : R.sup id < S.sup id := by
  have hle : R.sup id ≤ S.sup id - 1 := by
    apply Finset.sup_le
    intro i hi
    obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp (hR hi)
    have hi' : i ≤ S.sup id := Finset.le_sup (f := id) hiS
    change i ≤ _
    omega
  omega

private theorem b_interval {k p : ℕ} (t : ℕ) {R : Finset ℕ}
    (hkp : k < p) (hR : R.sup id < p) :
    insert p R ⊆ Ico k t ↔ p < t ∧ ∀ i ∈ R, k ≤ i := by
  rw [Finset.insert_subset_iff, Finset.mem_Ico]
  constructor
  · exact fun h => ⟨h.1.2, fun _ hi => (Finset.mem_Ico.mp (h.2 hi)).1⟩
  · rintro ⟨hpt, hlo⟩
    refine ⟨⟨hkp.le, hpt⟩, ?_⟩
    intro i hi
    have hi' : i ≤ R.sup id := Finset.le_sup (f := id) hi
    exact Finset.mem_Ico.mpr ⟨hlo i hi, by omega⟩

private theorem b_distance (k b p d t : ℕ) (R : Finset ℕ) :
    Near (k,t,insert b (insert p R)) (k,t+d,insert (p+d) R) := by
  have h1 : insert b (insert p R) \ insert (p+d) R ⊆ ({b,p} : Finset ℕ) := by
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_insert] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h2 : insert (p+d) R \ insert b (insert p R) ⊆ ({p+d} : Finset ℕ) := by
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_insert] at hi
    rw [Finset.mem_singleton]
    tauto
  have h1' := Finset.card_le_card h1
  have h2' := Finset.card_le_card h2
  have h3 := Finset.card_insert_le b ({p} : Finset ℕ)
  rw [Finset.card_singleton] at h2' h3
  simp only [Near]
  omega

private theorem b_thin_bound (k p d t : ℕ) :
    t < p + 1 + (2*k+1) ↔ t+d < p+d+1 + (2*k+1) := by
  omega

-- Both directions use the same pair. The undeformed tail R can be empty.
private theorem b_pair {n k t b d p : ℕ} {R : Finset ℕ} {x : Vertex}
    (hb : pivot k = b) (hd : jump k = d) (hp : b < p)
    (hR : R.sup id < p) (hbR : b ∉ R)
    (hx : x = (k,t,insert b (insert p R)) ∨ x = (k,t+d,insert (p+d) R))
    (hv : Valid n x) (ht : Thin x) :
    Good n x (flipB x) ∧ Thin (flipB x) ∧ ¬ LeftOver (flipB x) ∧ flipB (flipB x) = x := by
  obtain ⟨hkb, hdpos, heq⟩ := b_arith k
  rw [hb] at hkb
  rw [hd] at hdpos
  rw [hb, hd] at heq
  have hkp : k < p := by omega
  have hpd : p < p + d := by omega
  have hfree : ∀ a : ℕ, R.sup id < a → a ∉ R := by
    intro a ha haR
    exact ha.not_ge (Finset.le_sup (f := id) haR)
  have hpR := hfree p hR
  have hqR := hfree (p+d) (hR.trans hpd)
  have hbP : b ∉ insert p R := by simp [hp.ne, hbR]
  have hby : b ∉ insert (p+d) R := by simp [(hp.trans hpd).ne, hbR]
  have hbx : b ∈ insert b (insert p R) := Finset.mem_insert_self _ _
  have hsupx : (insert b (insert p R)).sup id = p := by
    rw [Finset.sup_insert, Finset.sup_insert]
    change max b (max p (R.sup id)) = p
    omega
  have hsupy : (insert (p+d) R).sup id = p+d := by
    rw [Finset.sup_insert]
    change max (p+d) (R.sup id) = p+d
    omega
  have hfx : flipB (k,t,insert b (insert p R)) = (k,t+d,insert (p+d) R) := by
    simp only [flipB, hb, hd, hsupx, if_pos hbx, Finset.erase_insert_of_ne hp.ne,
      Finset.erase_insert hpR, Finset.erase_insert hbR]
  have hfy : flipB (k,t+d,insert (p+d) R) = (k,t,insert b (insert p R)) := by
    simp only [flipB, hb, hd, hsupy, if_neg hby, Finset.erase_insert hqR, Nat.add_sub_cancel]
  have hrx : ¬ LeftOver (k,t,insert b (insert p R)) := by
    simp only [LeftOver, hb, hsupx, if_pos hbx, not_le]
    exact hp
  have hry : ¬ LeftOver (k,t+d,insert (p+d) R) := by
    simp only [LeftOver, hb, hd, hsupy, if_neg hby, Finset.erase_insert hqR]
    omega
  have hvalid : Valid n (k,t,insert b (insert p R)) ↔ Valid n (k,t+d,insert (p+d) R) := by
    simp only [Valid]
    rw [Finset.insert_subset_iff, Finset.mem_Ico, b_interval t hkp hR,
      b_interval (t+d) (hkp.trans hpd) (hR.trans hpd),
      Finset.sum_insert hbP, Finset.sum_insert hpR, Finset.sum_insert hqR]
    constructor
    · rintro ⟨_, ⟨_, hpt, hlo⟩, hsum⟩
      exact ⟨by omega, ⟨by omega, hlo⟩, by omega⟩
    · rintro ⟨_, ⟨hpt, hlo⟩, hsum⟩
      exact ⟨by omega, ⟨⟨hkb.le, by omega⟩, by omega, hlo⟩, by omega⟩
  have hthin : Thin (k,t,insert b (insert p R)) ↔ Thin (k,t+d,insert (p+d) R) := by
    have hrs : R.sup Nat.succ ≤ p := by
      apply Finset.sup_le
      intro i hi
      have hi' : i ≤ R.sup id := Finset.le_sup (f := id) hi
      omega
    have htx : (insert k (insert b (insert p R))).sup Nat.succ = p+1 := by
      rw [Finset.sup_insert, Finset.sup_insert, Finset.sup_insert]
      change max (k+1) (max (b+1) (max (p+1) (R.sup Nat.succ))) = p+1
      omega
    have hty : (insert k (insert (p+d) R)).sup Nat.succ = p+d+1 := by
      rw [Finset.sup_insert, Finset.sup_insert]
      change max (k+1) (max (p+d+1) (R.sup Nat.succ)) = p+d+1
      omega
    simp only [Thin, htx, hty, Finset.mem_insert, hkb.ne, hkp.ne, (hkp.trans hpd).ne,
      false_or]
    exact and_congr Iff.rfl (b_thin_bound k p d t)
  have hcard : (insert b (insert p R)).card = (insert (p+d) R).card + 1 := by
    rw [Finset.card_insert_of_notMem hbP, Finset.card_insert_of_notMem hpR,
      Finset.card_insert_of_notMem hqR]
  have hnear := b_distance k b p d t R
  rcases hx with rfl | rfl
  · rw [hfx]
    exact ⟨⟨hvalid.mp hv, rfl, hnear, Or.inl hcard⟩, hthin.mp ht, hry, hfy⟩
  · rw [hfy]
    refine ⟨⟨hvalid.mpr hv, rfl, ?_, Or.inr hcard⟩, hthin.mpr ht, hrx, hfx⟩
    unfold Near
    rw [Nat.add_comm]
    exact hnear

theorem second_rule {n : ℕ} {x : Vertex} (hv : Valid n x) (ht : Thin x) (hr : ¬ LeftOver x) :
    Good n x (flipB x) ∧ Thin (flipB x) ∧ ¬ LeftOver (flipB x) ∧ flipB (flipB x) = x := by
  rcases x with ⟨k,t,S⟩
  by_cases hb : pivot k ∈ S
  · simp only [LeftOver, if_pos hb, not_le] at hr
    have hpos : 0 < S.sup id := by omega
    have hp := b_top hpos
    have hbe : pivot k ∈ S.erase (S.sup id) := Finset.mem_erase.mpr ⟨hr.ne, hb⟩
    have hR := b_below hpos (Finset.erase_subset (pivot k) (S.erase (S.sup id)))
    refine b_pair (k := k) (t := t) rfl rfl hr hR (Finset.notMem_erase _ _) (Or.inl ?_) hv ht
    rw [Finset.insert_comm, Finset.insert_erase hbe, Finset.insert_erase hp]
  · simp only [LeftOver, if_neg hb, not_le] at hr
    have hpos : 0 < S.sup id := by omega
    have hp := b_top hpos
    have hpt : S.sup id < t := (Finset.mem_Ico.mp (hv.2.1 hp)).2
    have hbe : pivot k ∉ S.erase (S.sup id) := fun h => hb (Finset.mem_erase.mp h).2
    refine b_pair (k := k) (t := t - jump k) (p := S.sup id - jump k) (R := S.erase (S.sup id))
      rfl rfl (by omega) (by omega) hbe (Or.inr ?_) hv ht
    rw [Nat.sub_add_cancel (show jump k ≤ t by omega),
      Nat.sub_add_cancel (show jump k ≤ S.sup id by omega), Finset.insert_erase hp]

def box (n : ℕ) : Finset Vertex :=
  (range (n+1) ×ˢ (range (n+1) ×ˢ (range n).powerset)).filter fun p =>
    p.1 ≤ p.2.1 ∧ p.2.2 ⊆ Ico p.1 p.2.1 ∧ p.2.1 + (∑ i ∈ p.2.2, (2*i+1)) = n

lemma box_iff {x : Vertex} {n : ℕ} : x ∈ box n ↔ Valid n x := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro v
    have hn := v.2.2
    have hk := v.1
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_product.mpr ⟨mem_range.mpr (by omega), mem_powerset.mpr ?_⟩⟩, v⟩
    intro i hi
    have hu := (mem_Ico.mp (v.2.1 hi)).2
    exact mem_range.mpr (by omega)

def Rest (x : Vertex) : Prop :=
  x.1 ∉ x.2.2 ∧ x.2.1 < (insert x.1 x.2.2).sup Nat.succ + (2*x.1+1) ∧ LeftOver x

lemma rest_iff (x : Vertex) : Rest x ↔ Thin x ∧ LeftOver x := by
  exact and_assoc.symm

end OMA.P_oeis_a290735_R3_H2_R1_H1

open OMA.P_oeis_a290735_R3_H2_R1_H1

/-- Outside the residual graph the two disjoint moves give a partial involution.
The first toggles the lowest allowed index. The second trades the pivot for
a change in the maximum, keeping the slack fixed. -/
theorem OMA.solution : OMA.R_oeis_a290735_R3_H2_R1.H1 := by
  classical
  intro n
  let move : Vertex → Vertex := fun x => if Thin x then flipB x else flipA x
  have act (x : Vertex) (hv : Valid n x) (hr : ¬ Rest x) :
      Good n x (move x) ∧ ¬ Rest (move x) ∧ move (move x) = x := by
    by_cases h : Thin x
    · have hl : ¬ LeftOver x := fun he => hr ((rest_iff x).mpr ⟨h,he⟩)
      obtain ⟨hg, ht, hn, hi⟩ := second_rule hv h hl
      rw [show move x = flipB x from if_pos h]
      exact ⟨hg, fun a => hn ((rest_iff _).mp a).2, (if_pos ht).trans hi⟩
    · obtain ⟨hg, ht, hi⟩ := first_rule hv h
      rw [show move x = flipA x from if_neg h]
      exact ⟨hg, fun a => ht ((rest_iff _).mp a).1, (if_neg ht).trans hi⟩
  refine ⟨move, ?_, ?_⟩
  · intro x hx y hy he
    have hx' := mem_filter.mp (show x ∈ _ from hx)
    have hy' := mem_filter.mp (show y ∈ _ from hy)
    have ex := (act x (box_iff.mp (mem_filter.mp hx'.1).1) hx'.2).2.2
    have ey := (act y (box_iff.mp (mem_filter.mp hy'.1).1) hy'.2).2.2
    exact ex.symm.trans ((congrArg move he).trans ey)
  · intro x hxo hr
    obtain ⟨hv,ho⟩ := mem_filter.mp hxo
    have vx : Valid n x := box_iff.mp hv
    obtain ⟨⟨vy,hk,hn,hc⟩,hs,_⟩ := act x vx hr
    obtain ⟨a,ha'⟩ := ho
    have he : Even (move x).2.2.card := by
      rcases hc with hc | hc
      · exact ⟨a, by omega⟩
      · exact ⟨a+1, by omega⟩
    have hlt : x.1 < n := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < x.2.2.card by omega)
      have hh := mem_Ico.mp (vx.2.1 hi)
      have ht := vx.2.2
      omega
    have hex : move x ≠ (n,n,∅) := by
      intro h
      have hn' : (move x).1 = n := congrArg Prod.fst h
      omega
    exact ⟨mem_erase.mpr ⟨hex,mem_filter.mpr ⟨box_iff.mpr vy,he⟩⟩,hs,hn,hk⟩

import OMAReductions.R_g_thomasse_charbit_R2
import Mathlib
/-!
# The in-degree bound for alpha-majority digraphs with few candidates

The statement proved is H1 of the imported split. Let every one of k voters rank the
candidates in V, let 3/4 <= α < 1 and t = ⌊1/(1-α)⌋. If V has at most t ⌊(t+4)/2⌋
candidates, for some candidate v fewer than |V|/t candidates are each
ranked above v by more than α k voters.

Scope. Any number of voters is allowed. Larger sets of candidates are H2 of the split; this
file does not settle them, nor the conjecture.

Credit. The proof rests on a case of the Caccetta-Haggkvist conjecture: a nonempty finite digraph on n
vertices without directed cycles of length at most t (loops and pairs of opposite arcs
count) and with all out-degrees at least d has more than t d vertices, if t is at least 4
and 2 d is at most t + 4. J. Shen (On the girth of digraphs, Discrete Mathematics 211,
2000) proved this for 2 d at most t + 2 by an induction with degree deficits; the proof
here follows that plan, with copies of vertices in place of deficits. Small d were settled
earlier by Caccetta and Haggkvist, Hamidoune, and Hoang and Reed. No priority is claimed.

Outline. Remove few vertices and repair lost out-degrees by adding copies of a successor;
this keeps short cycles away and gives lower bounds, by induction on d, for the number of
vertices within distance i of a vertex. Counting ordered pairs of vertices with forward
radius ⌊t/2⌋ and reverse radius ⌈t/2⌉, the diagonal counted twice, gives the bound on n.
-/

namespace ThomasseCharbit

open Finset

def InRange (t N : ℕ) : Prop := N ≤ t * ((t + 4) / 2)

def Part (P : ℕ → ℕ → Prop) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (k : ℕ), 0 < k → ∀ (r : Fin k → (V ≃ Fin (Fintype.card V)))
    (α : ℝ), 3/4 ≤ α → α < 1 →
    P (Int.toNat ⌊1/(1-α)⌋) (Fintype.card V) → ∃ v : V,
    ((Finset.univ.filter fun u =>
      α * k < ((Finset.univ.filter fun i => r i u < r i v).card : ℝ)).card : ℝ)
      < (Fintype.card V : ℝ) / (⌊1/(1-α)⌋ : ℤ)

def H1 : Prop := Part InRange
def Free {V : Type} (t : ℕ) (D : V → Finset V) : Prop :=
  ∀ S : Finset V, S.Nonempty → S.card ≤ t → ∃ x ∈ S, ∀ y ∈ S, y ∉ D x

def Bound (t d : ℕ) : Prop :=
  ∀ {V : Type} [DecidableEq V] (D : V → Finset V) (U : Finset V),
    Free t D → U.Nonempty → (∀ x ∈ U, D x ⊆ U) →
    (∀ x ∈ U, d ≤ (D x).card) → t * d < U.card



end ThomasseCharbit

namespace ThomasseCharbit
open Finset

variable {V : Type} [DecidableEq V] {D : V → Finset V} {t d : ℕ}

/-- Build up the closed out-ball, using arcs from v to the members of D v. -/
def ball (D : V → Finset V) (x : V) : ℕ → Finset V
  | 0 => {x}
  | i+1 => ball D x i ∪ (ball D x i).biUnion D

lemma step (x : V) (i : ℕ) : ball D x i ⊆ ball D x (i+1) := by
  rw [ball]
  exact subset_union_left

lemma root (x : V) (i : ℕ) : x ∈ ball D x i := by
  induction i with
  | zero => simp [ball]
  | succ i ih => exact step x i ih

lemma edges {x y : V} {i : ℕ} (hy : y ∈ ball D x i) : D y ⊆ ball D x (i+1) := by
  rw [ball]
  intro z hz
  exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨y, hy, hz⟩))

lemma within {U : Finset V} (closed : ∀ x ∈ U, D x ⊆ U)
    {x : V} (hx : x ∈ U) (i : ℕ) : ball D x i ⊆ U := by
  induction i with
  | zero => simpa [ball]
  | succ i ih =>
    rw [ball]
    refine union_subset ih ?_
    intro y hy
    obtain ⟨z, hz, hzy⟩ := mem_biUnion.mp hy
    exact closed z (ih hz) hzy

lemma chain {x y : V} {i : ℕ} (hy : y ∈ ball D x i) :
    ∃ S : Finset V, S.card ≤ i ∧ x ∈ insert y S ∧
      ∀ u ∈ S, ∃ v ∈ insert y S, v ∈ D u := by
  induction i generalizing y with
  | zero =>
    have : y = x := by simpa [ball] using hy
    subst y
    exact ⟨∅, by simp⟩
  | succ i ih =>
    rw [ball] at hy
    rcases mem_union.mp hy with h | h
    · obtain ⟨S, hs, hxs, e⟩ := ih h
      exact ⟨S, by omega, hxs, e⟩
    obtain ⟨z, hz, hzy⟩ := mem_biUnion.mp h
    obtain ⟨S, hs, hxs, e⟩ := ih hz
    refine ⟨insert z S, (card_insert_le _ _).trans (by omega), mem_insert_of_mem hxs, ?_⟩
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨y, mem_insert_self _ _, hzy⟩
    obtain ⟨v, hv, huv⟩ := e u hu
    exact ⟨v, mem_insert_of_mem hv, huv⟩

lemma separated (free : Free t D) {x y : V} {i j : ℕ} (len : i + j ≤ t)
    (xy : y ∈ ball D x i) (yx : x ∈ ball D y j) : x = y := by
  by_contra ne
  obtain ⟨S, hs, hx, e⟩ := chain xy
  obtain ⟨T, ht, hy, f⟩ := chain yx
  have xs : x ∈ S := (mem_insert.mp hx).resolve_left ne
  have yt : y ∈ T := (mem_insert.mp hy).resolve_left (Ne.symm ne)
  obtain ⟨z, hz, h⟩ := free (S ∪ T) ⟨x, mem_union_left _ xs⟩
    ((card_union_le _ _).trans (by omega))
  rcases mem_union.mp hz with hz | hz
  · obtain ⟨v, hv, ed⟩ := e z hz
    exact h v ((insert_subset (mem_union_right _ yt) subset_union_left) hv) ed
  · obtain ⟨v, hv, ed⟩ := f z hz
    exact h v ((insert_subset (mem_union_left _ xs) subset_union_right) hv) ed

lemma source (free : Free t D) (S : Finset V) (ne : S.Nonempty) (small : S.card ≤ t) :
    ∃ z ∈ S, ∀ x ∈ S, z ∉ D x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨u, hu, stop⟩ := free S ne small
    by_cases h : (S.erase u).Nonempty
    · obtain ⟨z, hz, ok⟩ := ih _ (erase_ssubset hu) h (card_erase_le.trans small)
      refine ⟨z, mem_of_mem_erase hz, fun x hx => ?_⟩
      by_cases eq : x = u
      · subst x
        exact stop z (mem_of_mem_erase hz)
      exact ok x (mem_erase.mpr ⟨eq, hx⟩)
    refine ⟨u, hu, fun x hx => ?_⟩
    have eq : x = u := by
      by_contra hne
      exact h ⟨x, mem_erase.mpr ⟨hne, hx⟩⟩
    subst x
    exact stop u hu

/-- Repair lost outdegree on A by copying one retained successor per vertex. -/
lemma repair (ih : Bound t d) (free : Free t D) (P A : Finset V) (m : ℕ)
    (ne : P.Nonempty) (_sub : A ⊆ P)
    (good : ∀ x ∈ P, x ∉ A → d ≤ (D x ∩ P).card)
    (live : ∀ x ∈ A, (D x ∩ P).Nonempty)
    (loss : ∀ x ∈ A, d ≤ (D x ∩ P).card + m) :
    t*d < P.card + A.card*m := by
  have sel (x : V) : ∃ y, x ∈ A → y ∈ D x ∩ P := by
    by_cases hx : x ∈ A
    · obtain ⟨y, hy⟩ := live x hx
      exact ⟨y, fun _ => hy⟩
    exact ⟨x, fun h => (hx h).elim⟩
  choose f hf using sel
  let π : V ⊕ (V × ℕ) → V := Sum.elim id (fun p => f p.1)
  let U := P.disjSum (A ×ˢ range m)
  let C (x : V) := if x ∈ A then ({x} : Finset V) ×ˢ range m else ∅
  let E (w : V ⊕ (V × ℕ)) := (D (π w) ∩ P).disjSum (C (π w))
  have copies (x y : V) (n : ℕ) (h : (y,n) ∈ C x) : y = x ∧ x ∈ A ∧ n < m := by
    by_cases ha : x ∈ A
    · simpa [C, ha, and_comm, eq_comm] using h
    simp [C, ha] at h
  have proj (w) (hw : w ∈ U) : π w ∈ P := by
    cases w with
    | inl x => simpa [π, U] using hw
    | inr p =>
      have hp : p.1 ∈ A ∧ p.2 < m := by simpa [U] using hw
      exact (mem_inter.mp (hf _ hp.1)).2
  have orig (w x) : Sum.inl x ∈ E w ↔ x ∈ D (π w) ∩ P := by simp [E]
  have dup (w p) : Sum.inr p ∈ E w ↔ p ∈ C (π w) := by simp [E]
  have maps (w z) (h : z ∈ E w) : π z ∈ D (π w) := by
    cases z with
    | inl x => exact (mem_inter.mp ((orig w x).mp h)).1
    | inr p =>
      obtain ⟨e, ha, _⟩ := copies _ p.1 p.2 ((dup w p).mp h)
      change f p.1 ∈ D (π w)
      rw [e]
      exact (mem_inter.mp (hf _ ha)).1
  have fr : Free t E := by
    intro S hs ht
    obtain ⟨x, hx, stop⟩ := free (S.image π) (hs.image _) (card_image_le.trans ht)
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    exact ⟨w, hw, fun z hz h => stop _ (mem_image_of_mem _ hz) (maps _ _ h)⟩
  have closed : ∀ w ∈ U, E w ⊆ U := by
    intro w _ z hz
    cases z with
    | inl x => simpa [U] using (mem_inter.mp ((orig w x).mp hz)).2
    | inr p =>
      obtain ⟨e, ha, hn⟩ := copies _ p.1 p.2 ((dup w p).mp hz)
      simp [U, e, ha, hn]
  have deg : ∀ w ∈ U, d ≤ (E w).card := by
    intro w hw
    by_cases ha : π w ∈ A
    · simpa [E, C, ha] using loss _ ha
    simpa [E, C, ha] using good _ (proj _ hw) ha
  obtain ⟨x, hx⟩ := ne
  simpa [U] using ih E U fr ⟨Sum.inl x, by simp [U, hx]⟩ closed deg

/-- Here a counts the remaining boundary vertices after the possible deletion.
In the first branch the slack is at least the square of the difference of r and b.
In the second branch b can be at most two. -/
lemma cost {r i a b p : ℕ} (hr : 1 ≤ r) (size : 2*(r+1) ≤ t+4)
    (hi : 2*i ≤ t+1) (hp : p + b ≤ i*(r+1)) (hab : a+b < 2*(r+1))
    (hb : 1 ≤ b) (cut : a + b + 1 < 2*(r+1) ∨ t < a) :
    p + a*(b-1) ≤ t*r := by
  have hri : r-1 ≤ t-i := by omega
  have aux : (r-1)*(r-1) ≤ (t-i)*(r-1) :=
    Nat.mul_le_mul_right _ hri
  have eq : t-i+i=t := by omega
  have er : r-1+1=r := by omega
  have eb : b-1+1=b := by omega
  rcases cut with h | h
  · have ha : a+b ≤ 2*r := by omega
    have he := Nat.mul_le_mul_right (b-1) ha
    nlinarith [sq_nonneg ((r : ℤ) - b)]
  · have eb' : b ≤ 2 := by omega
    rcases show b = 1 ∨ b = 2 by omega with e | e
    · subst b
      simp only [Nat.sub_self, mul_zero, add_zero]
      nlinarith [Nat.mul_le_mul_left (r-1) (show i ≤ t by omega)]
    · subst b
      have ht' : t = 2*r-2 := by omega
      have ha : a ≤ 2*r-1 := by omega
      have hii : i ≤ r-1 := by omega
      simp only [show 2-1=1 by omega, mul_one]
      nlinarith [Nat.mul_le_mul_right (r+1) hii, sq_nonneg ((r : ℤ)-2)]

/-- P is the preceding ball, A its outer layer, and b the size of the new layer.
A source of A can be deleted without increasing any remaining deficit on A. -/
lemma thin {r i b : ℕ} (hr : 1 ≤ r) (size : 2*(r+1) ≤ t+4)
    (ih : Bound t r) (free : Free t D) (P A : Finset V)
    (ne : (P \ A).Nonempty) (sub : A ⊆ P)
    (hi : 2*i ≤ t+1) (hp : P.card + b ≤ i*(r+1))
    (hab : A.card + b < 2*(r+1)) (hb : b < r+1)
    (inner : ∀ x ∈ P, x ∉ A → r+1 ≤ (D x ∩ P).card)
    (outer : ∀ x ∈ P, r+1 ≤ (D x ∩ P).card + b) : False := by
  obtain ⟨w, hw⟩ := ne
  obtain ⟨wp, wa⟩ := mem_sdiff.mp hw
  by_cases zero : b = 0
  · subst b
    have large := inner w wp wa
    have big : r+1 ≤ P.card := large.trans (card_le_card inter_subset_right)
    have nz : (P.erase w).Nonempty := card_pos.mp (by rw [card_erase_of_mem wp]; omega)
    have good (x) (hx : x ∈ P.erase w) (_ : x ∉ (∅ : Finset V)) :
        r ≤ (D x ∩ P.erase w).card := by
      have lo := outer x (mem_of_mem_erase hx)
      have incl : (D x ∩ P).erase w ⊆ D x ∩ P.erase w := by
        intro z hz
        simp only [mem_erase, mem_inter] at hz ⊢
        tauto
      have cc := card_le_card incl
      have cl : (D x ∩ P).card - 1 ≤ ((D x ∩ P).erase w).card := pred_card_le_card_erase
      omega
    have hh := repair ih free (P.erase w) ∅ 0 nz (empty_subset _) good
      (by simp) (by simp)
    rw [card_erase_of_mem wp, mul_zero, add_zero] at hh
    have hu : i * (r+1) ≤ t*r+1 := by
      have aa := Nat.mul_le_mul_left (r-1) (show i ≤ t by omega)
      nlinarith [show r-1+1=r by omega]
    omega
  have hb1 : 1 ≤ b := by omega
  have del : ∃ Z : Finset V, Z ⊆ A ∧ Z.card ≤ 1 ∧
      (∀ x ∈ A, ∀ z ∈ Z, z ∉ D x) ∧
      ((A \ Z).card + b + 1 < 2*(r+1) ∨ t < (A \ Z).card) := by
    by_cases h : A.card ≤ t
    · by_cases hne : A.Nonempty
      · obtain ⟨z, hz, no⟩ := source free A hne h
        refine ⟨{z}, singleton_subset_iff.mpr hz, by simp, ?_, Or.inl ?_⟩
        · intro x hx y hy
          have : y = z := mem_singleton.mp hy
          exact this.symm ▸ no x hx
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr hz), card_singleton]
        have := card_pos.mpr hne
        omega
      have em : A = ∅ := not_nonempty_iff_eq_empty.mp hne
      subst A
      exact ⟨∅, empty_subset _, by simp, by simp, Or.inl (by simp; omega)⟩
    exact ⟨∅, empty_subset _, by simp, by simp, Or.inr (by simpa using Nat.lt_of_not_ge h)⟩
  obtain ⟨Z, za, z1, no, cut⟩ := del
  have nw : (P \ Z).Nonempty := ⟨w, mem_sdiff.mpr ⟨wp, fun h => wa (za h)⟩⟩
  have good (x) (hx : x ∈ P \ Z) (hn : x ∉ A \ Z) :
      r ≤ (D x ∩ (P \ Z)).card := by
    obtain ⟨xp, xz⟩ := mem_sdiff.mp hx
    have lo := inner x xp (fun h => hn (mem_sdiff.mpr ⟨h, xz⟩))
    have incl : D x ∩ P ⊆ (D x ∩ (P \ Z)) ∪ Z := by
      intro y hy
      simp only [mem_inter, mem_sdiff, mem_union] at hy ⊢
      tauto
    have cc := (card_le_card incl).trans (card_union_le _ _)
    omega
  have remain (x) (hx : x ∈ A \ Z) : r+1 ≤ (D x ∩ (P \ Z)).card + b := by
    have xa := (mem_sdiff.mp hx).1
    have incl : D x ∩ P ⊆ D x ∩ (P \ Z) := by
      intro y hy
      obtain ⟨xy, yp⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨xy, mem_sdiff.mpr ⟨yp, fun yz => no x xa y yz xy⟩⟩
    exact (outer x (sub xa)).trans (Nat.add_le_add_right (card_le_card incl) _)
  have lo := repair ih free (P \ Z) (A \ Z) (b-1) nw
    (sdiff_subset_sdiff sub (Subset.refl _)) good
    (fun x hx => card_pos.mp (by have := remain x hx; omega))
    (fun x hx => by have := remain x hx; omega)
  have pa : (P \ Z).card ≤ P.card := card_le_card sdiff_subset
  have aa : (A \ Z).card ≤ A.card := card_le_card sdiff_subset
  exact (cost hr size hi (by omega : (P \ Z).card+b ≤ i*(r+1))
    (by omega : (A \ Z).card+b < 2*(r+1)) hb1 cut).not_gt lo

/-- The two preceding ball sizes rule out a first failure of linear growth. -/
lemma growth {r : ℕ} (ht : 4 ≤ t) (hr : 1 ≤ r) (size : 2*(r+1) ≤ t+4)
    (ih : Bound t r) (free : Free t D) {U : Finset V} (closed : ∀ x ∈ U, D x ⊆ U)
    (deg : ∀ x ∈ U, r+1 ≤ (D x).card) {x : V} (hx : x ∈ U)
    (i : ℕ) (hi : 2*i ≤ t+1) : i*(r+1) < (ball D x i).card := by
  induction i using Nat.strong_induction_on with
  | h i prev =>
    match i with
    | 0 => simp [ball]
    | 1 =>
      obtain ⟨v, hv, stop⟩ := free {x} (by simp) (by simp; omega)
      have vx := mem_singleton.mp hv
      subst v
      have loop := stop x (mem_singleton_self _)
      have inc : insert x (D x) ⊆ ball D x 1 :=
        insert_subset (root _ _) (edges (root x 0))
      have low := card_le_card inc
      rw [card_insert_of_notMem loop] at low
      simpa only [one_mul] using (Nat.lt_of_succ_le ((Nat.succ_le_succ (deg x hx)).trans low))
    | j+2 =>
      let Q := ball D x j
      let P := ball D x (j+1)
      let B := ball D x (j+2)
      let A := P \ Q
      let b := (B \ P).card
      have qp : Q ⊆ P := step _ _
      have pb : P ⊆ B := step _ _
      have aeq : A.card + Q.card = P.card := card_sdiff_add_card_eq_card qp
      have beq : b + P.card = B.card := card_sdiff_add_card_eq_card pb
      have qlo : j*(r+1) < Q.card := prev j (by omega) (by omega)
      have plo : (j+1)*(r+1) < P.card := prev (j+1) (by omega) (by omega)
      by_contra! bad
      change B.card ≤ (j+2)*(r+1) at bad
      rw [Nat.add_mul, one_mul] at plo
      rw [Nat.add_mul] at bad
      have ab : A.card + b < 2*(r+1) := by omega
      have bs : b < r+1 := by omega
      have pq : (P \ A).Nonempty :=
        ⟨x, mem_sdiff.mpr ⟨root x _, fun h => (mem_sdiff.mp h).2 (root x _)⟩⟩
      refine thin hr size ih free P A pq sdiff_subset hi
        (by rw [Nat.add_mul]; omega : P.card + b ≤ (j+2)*(r+1)) ab bs ?_ ?_
      · intro y hy hn
        have yq : y ∈ Q := by
          by_contra h
          exact hn (mem_sdiff.mpr ⟨hy,h⟩)
        rw [inter_eq_left.mpr (show D y ⊆ P from edges yq)]
        exact deg y (within closed hx _ hy)
      · intro y hy
        have inc : D y ⊆ (D y ∩ P) ∪ (B \ P) := by
          intro z hz
          by_cases h : z ∈ P
          · exact mem_union_left _ (mem_inter.mpr ⟨hz,h⟩)
          exact mem_union_right _ (mem_sdiff.mpr ⟨edges hy hz, h⟩)
        exact (deg y (within closed hx _ hy)).trans
          ((card_le_card inc).trans (card_union_le _ _))

/-- Count ordered pairs at complementary radii, allowing the diagonal twice. -/
lemma count_balls (free : Free t D) {U : Finset V} (ne : U.Nonempty)
    (closed : ∀ x ∈ U, D x ⊆ U) {i j : ℕ} (len : i+j=t)
    (left : ∀ x ∈ U, i*d < (ball D x i).card)
    (right : ∀ x ∈ U, j*d < (ball D x j).card) : t*d < U.card := by
  let R (x : V) := U.filter fun y => x ∈ ball D y j
  have filt (p : V → Prop) [DecidablePred p] :
      (U.filter p).card = ∑ x ∈ U, if p x then 1 else 0 := by
    rw [← sum_filter]
    simp
  have swap : ∑ x ∈ U, (R x).card = ∑ y ∈ U, (ball D y j).card := by
    simp only [R, filt]
    rw [sum_comm]
    refine sum_congr rfl fun y hy => ?_
    rw [← filt]
    have eq : (U.filter fun x => x ∈ ball D y j) = ball D y j := by
      ext x
      exact mem_filter.trans ⟨And.right, fun h => ⟨within closed hy j h,h⟩⟩
    rw [eq]
  have cap (x) (hx : x ∈ U) : (ball D x i).card + (R x).card ≤ U.card + 1 := by
    have a : ball D x i ∪ R x ⊆ U := union_subset (within closed hx i) (filter_subset _ _)
    have b : ball D x i ∩ R x ⊆ {x} := by
      intro y hy
      obtain ⟨h, h'⟩ := mem_inter.mp hy
      exact mem_singleton.mpr (separated free len.le h (mem_filter.mp h').2).symm
    rw [← card_union_add_card_inter]
    simpa using Nat.add_le_add (card_le_card a) (card_le_card b)
  by_contra! bad
  have lo : ∑ _x ∈ U, (U.card + 1) <
      ∑ x ∈ U, ((ball D x i).card + (ball D x j).card) := by
    apply sum_lt_sum_of_nonempty ne
    intro x hx
    rw [← len, Nat.add_mul] at bad
    have hl := left x hx
    have hr := right x hx
    omega
  have upper := sum_le_sum cap
  rw [sum_add_distrib, swap, ← sum_add_distrib] at upper
  exact lo.not_ge upper

/-- The exact Caccetta–Häggkvist inequality for t ≥ 4 and 2d ≤ t+4. -/
theorem graph_bound (ht : 4 ≤ t) (size : 2*d ≤ t+4) : Bound t d := by
  induction d with
  | zero =>
    intro V _ D U _ ne _ _
    simpa using card_pos.mpr ne
  | succ r ih =>
    intro V _ D U free ne closed deg
    by_cases zero : r = 0
    · subst r
      simp only [zero_add, mul_one]
      by_contra! small
      obtain ⟨x, hx, stop⟩ := free U ne small
      obtain ⟨y, hy⟩ := card_pos.mp (deg x hx)
      exact stop y (closed x hx hy) hy
    have g (x) (hx : x ∈ U) (i) (hi : 2*i ≤ t+1) :=
      growth ht (by omega : 1 ≤ r) size (ih (by omega)) free closed deg hx i hi
    exact count_balls (d := r+1) free ne closed (by omega : t/2+(t+1)/2=t)
      (fun x hx => g x hx _ (by omega)) (fun x hx => g x hx _ (by omega))

lemma low_degree [Fintype V] [Nonempty V] (ht : 4 ≤ t) (free : Free t D)
    (small : InRange t (Fintype.card V)) : ∃ x, t*(D x).card < Fintype.card V := by
  obtain ⟨x, _, hx⟩ := exists_min_image univ (fun y => (D y).card) univ_nonempty
  let d := min (D x).card ((t+4)/2)
  have hd : d ≤ (t+4)/2 := min_le_right _ _
  have bound := graph_bound ht (by omega : 2*d ≤ t+4) D univ free univ_nonempty
    (fun _ _ => subset_univ _) (fun y hy => (min_le_left _ _).trans (hx y hy))
  rw [card_univ] at bound
  have h : (D x).card ≤ (t+4)/2 := by
    by_contra! hn
    have eq : d = (t+4)/2 := min_eq_right hn.le
    rw [eq] at bound
    exact bound.not_ge small
  rw [show d = (D x).card from min_eq_left h] at bound
  exact ⟨x,bound⟩

lemma free_of_orders {k : ℕ} (r : Fin k → V → ℕ)
    (loss : ∀ x, ∀ y ∈ D x, t*(univ.filter fun i => ¬ r i y < r i x).card < k) :
    Free t D := by
  intro S ne small
  by_contra! fail
  have choice (x : V) : ∃ y, x ∈ S → y ∈ S ∧ y ∈ D x := by
    by_cases h : x ∈ S
    · obtain ⟨y, hy, edge⟩ := fail x h
      exact ⟨y, fun _ => ⟨hy,edge⟩⟩
    exact ⟨x, fun e => (h e).elim⟩
  choose f hf using choice
  let B (x : V) := univ.filter fun i => ¬ r i (f x) < r i x
  have cover : (univ : Finset (Fin k)) ⊆ S.biUnion B := by
    intro i _
    obtain ⟨x, hx, low⟩ := exists_min_image S (r i) ne
    exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr
      ⟨mem_univ i, not_lt_of_ge (low _ (hf x hx).1)⟩⟩
  have total := (card_le_card cover).trans (card_biUnion_le)
  rw [card_univ, Fintype.card_fin] at total
  have strict : ∑ x ∈ S, t*(B x).card < ∑ _x ∈ S, k :=
    sum_lt_sum_of_nonempty ne (fun x hx => loss x _ (hf x hx).2)
  rw [← mul_sum, sum_const, smul_eq_mul] at strict
  exact strict.not_ge ((Nat.mul_le_mul_right k small).trans (Nat.mul_le_mul_left t total))

theorem proved : H1 := by
  intro V _ _ _ k _ r α ha hu small
  let t := Int.toNat ⌊1/(1-α)⌋
  have pos : (0 : ℝ) < 1-α := sub_pos.mpr hu
  have h4 : (4 : ℤ) ≤ ⌊1/(1-α)⌋ := by
    rw [Int.le_floor, le_div_iff₀ pos]
    norm_num
    linarith
  have ht : 4 ≤ t := by unfold t; omega
  have ht' : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have cast : (t : ℝ) = (⌊1/(1-α)⌋ : ℤ) := by
    exact_mod_cast (show (t : ℤ) = ⌊1/(1-α)⌋ from Int.toNat_of_nonneg (by omega))
  have lim : (t : ℝ)*(1-α) ≤ 1 := by
    rw [← le_div_iff₀ pos, cast]
    exact Int.floor_le _
  let D (x : V) := univ.filter fun y =>
    α * k < ((univ.filter fun i => r i y < r i x).card : ℝ)
  have free : Free t D := by
    apply free_of_orders (fun i v => (r i v).val)
    intro x y edge
    let a := (univ.filter fun i => r i y < r i x).card
    let b := (univ.filter fun i => ¬ r i y < r i x).card
    have votes : α*k < (a : ℝ) := (mem_filter.mp edge).2
    have part : a + b = k := by
      simpa only [card_univ, Fintype.card_fin, a, b] using
        card_filter_add_card_filter_not (s := univ) (fun i => r i y < r i x)
    have sum : (a : ℝ) + b = k := by exact_mod_cast part
    have less : (b : ℝ) < (1-α)*k := by linarith
    have real : (t : ℝ)*b < k := calc
      _ < (t : ℝ)*((1-α)*k) := mul_lt_mul_of_pos_left less ht'
      _ ≤ k := by
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right lim (Nat.cast_nonneg k)).trans_eq (one_mul _)
    change t*b < k
    exact_mod_cast real
  obtain ⟨x, hx⟩ := low_degree ht free small
  refine ⟨x, ?_⟩
  rw [← cast, lt_div_iff₀ ht', mul_comm]
  exact_mod_cast hx

end ThomasseCharbit

theorem OMA.solution : OMA.R_g_thomasse_charbit_R2.H1 := ThomasseCharbit.proved

import OMAStatements.S_sylver_coinage_16
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Combinatorics.Pigeonhole

-- Reduction sylver-coinage-16.R2 of Sylver coinage: who wins after the opening 16?
-- Credit: @minimumnz

/-
A finite board for every exit from the multiples of four.

H1 asks for finite losing tables for 16 followed by a reply congruent to
two modulo four. H2 asks for a coloring of the game played on multiples
of four, together with finite tables at each exit from that game. The
only recursive edges in H2 stay within the multiples of four. Neither
step invokes Win or Lose. Both questions remain open here.

The bound is intentionally generous. For a better certificate one can
use repeat_cut directly whenever the two required cuts have been tested.
A cut records b time layers indexed by the even coins and offsets from
the smallest odd coin, together with one bit of history per even base.
No conjectured period, external computation or classification of a
specific winning move is used below.

Credits. The odd opening argument is Hutchings's theorem. The periodicity
of the game with gcd two is classical, discussed for example by Sicherman
in Integers 2 (2002), G02. The LTS work by @yaosio on quiet enders and
Noetherianity, the split into residue classes by @csjune, and the opening
ledger of the Cilibrasi project motivated this separate proof. The board
coding and explicit finite cutoff below are derived here from the rules.
-/

open OMA.S_sylver_coinage_16

namespace OMA.R_sylver_coinage_16_R2

section

/- Finite game facts. -/
lemma coin_in {S : Finset ℕ} {x : ℕ} (h : x ∈ S) :
    x ∈ AddSubmonoid.closure (S : Set ℕ) :=
  AddSubmonoid.subset_closure h

lemma monotone_coins {S T : Finset ℕ} (h : S ⊆ T) :
    AddSubmonoid.closure (S : Set ℕ) ≤ AddSubmonoid.closure (T : Set ℕ) :=
  AddSubmonoid.closure_mono (show (S : Set ℕ) ⊆ T from fun _ hx => h hx)

lemma extend_coins {S T : Finset ℕ}
    (h : AddSubmonoid.closure (S : Set ℕ) ≤ AddSubmonoid.closure (T : Set ℕ)) (x : ℕ) :
    AddSubmonoid.closure ((insert x S : Finset ℕ) : Set ℕ) ≤
      AddSubmonoid.closure ((insert x T : Finset ℕ) : Set ℕ) := by
  apply AddSubmonoid.closure_le.mpr
  intro n hn
  rcases Finset.mem_insert.mp hn with rfl | hn
  · exact coin_in (Finset.mem_insert_self _ _)
  · exact monotone_coins (Finset.subset_insert _ T) (h (coin_in hn))

lemma same_child {S T : Finset ℕ}
    (h : AddSubmonoid.closure (S : Set ℕ) = AddSubmonoid.closure (T : Set ℕ)) (x : ℕ) :
    AddSubmonoid.closure ((insert x S : Finset ℕ) : Set ℕ) =
      AddSubmonoid.closure ((insert x T : Finset ℕ) : Set ℕ) :=
  le_antisymm (extend_coins h.le x) (extend_coins h.ge x)

lemma transport_loss {S : Finset ℕ} (l : Lose S) :
    ∀ T : Finset ℕ, AddSubmonoid.closure (S : Set ℕ) = AddSubmonoid.closure (T : Set ℕ) →
      Lose T := by
  refine Lose.rec
    (motive_1 := fun U _ => ∀ T : Finset ℕ,
      AddSubmonoid.closure (U : Set ℕ) = AddSubmonoid.closure (T : Set ℕ) → Win T)
    (motive_2 := fun U _ => ∀ T : Finset ℕ,
      AddSubmonoid.closure (U : Set ℕ) = AddSubmonoid.closure (T : Set ℕ) → Lose T)
    ?_ ?_ l
  · intro U n legal safe _ ih T h
    exact Win.intro T n (by unfold Legal at *; rw [← h]; exact legal) safe
      (ih _ (same_child h n))
  · intro U _ ih T h
    exact Lose.intro T fun n legal safe =>
      ih n (by unfold Legal at legal ⊢; rw [h]; exact legal) safe _ (same_child h n)

lemma loss_congr {S T : Finset ℕ}
    (h : AddSubmonoid.closure (S : Set ℕ) = AddSubmonoid.closure (T : Set ℕ)) :
    Lose S ↔ Lose T :=
  ⟨fun l => transport_loss l _ h, fun l => transport_loss l _ h.symm⟩

lemma incompatible {S : Finset ℕ} (l : Lose S) : ¬ Win S := by
  refine Lose.rec (motive_1 := fun U _ => ¬ Lose U) (motive_2 := fun U _ => ¬ Win U)
    ?_ ?_ l
  · intro U n legal safe _ ih h
    cases h with
    | intro _ f => exact ih (f n legal safe)
  · intro U _ ih h
    cases h with
    | intro _ n legal safe q => exact ih n legal safe q

lemma finite_total_aux (b k : ℕ) (S : Finset ℕ)
    (hb : ∀ x ≥ b, x ∈ AddSubmonoid.closure (S : Set ℕ))
    (hk : (Finset.range b \ S).card ≤ k) : Win S ∨ Lose S := by
  induction k generalizing S with
  | zero =>
    right
    apply Lose.intro
    intro x hx _
    have h1 : x < b := Nat.lt_of_not_ge fun e => hx.2 (hb x e)
    have h2 := Finset.mem_sdiff.mpr
      (show x ∈ Finset.range b ∧ x ∉ S from ⟨Finset.mem_range.mpr h1, fun e => hx.2 (coin_in e)⟩)
    have := Finset.card_pos.mpr ⟨x, h2⟩
    omega
  | succ k ih =>
    by_cases w : Win S
    · exact Or.inl w
    right
    apply Lose.intro
    intro n hn safe
    have lt : n < b := Nat.lt_of_not_ge fun e => hn.2 (hb n e)
    have sub : Finset.range b \ insert n S ⊂ Finset.range b \ S := by
      constructor
      · exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert _ _)
      · intro le
        have h : n ∈ Finset.range b \ S :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr lt, fun e => hn.2 (coin_in e)⟩
        exact (Finset.mem_sdiff.mp (le h)).2 (Finset.mem_insert_self _ _)
    exact (ih (insert n S)
      (fun x h => monotone_coins (Finset.subset_insert _ S) (hb x h))
      (by have := Finset.card_lt_card sub; omega)).resolve_right
      (fun h => w (Win.intro S n hn safe h))

lemma finite_total {S : Finset ℕ} {b : ℕ}
    (h : ∀ x ≥ b, x ∈ AddSubmonoid.closure (S : Set ℕ)) : Win S ∨ Lose S :=
  finite_total_aux b _ S h (le_refl _)

lemma finite_loss {S : Finset ℕ} {b : ℕ}
    (h : ∀ x ≥ b, x ∈ AddSubmonoid.closure (S : Set ℕ)) :
    Lose S ↔ ∀ n, Legal S n → n ≠ 1 → ¬ Lose (insert n S) := by
  constructor
  · exact fun l n hn safe q => incompatible l (Win.intro S n hn safe q)
  · intro f
    apply Lose.intro
    intro n hn safe
    exact (finite_total (b := b) (S := insert n S)
      fun x hx => monotone_coins (Finset.subset_insert _ S) (h x hx)).resolve_right
      (f n hn safe)

end

section

/- A contains only even coins and covers every even number from 2b on.
   For t positive, add the smallest odd coin 2t+1 and a set of offsets J. -/
variable {b t u : ℕ} {A J : Finset ℕ}

lemma even_closed (ha : ∀ n ∈ A, n % 2 = 0) {x : ℕ}
    (h : x ∈ AddSubmonoid.closure (A : Set ℕ)) : x % 2 = 0 := by
  induction h using AddSubmonoid.closure_induction with
  | mem y hy => exact ha y hy
  | zero => rfl
  | add x y _ _ hx hy => omega

lemma far_odd (ha : ∀ x ≥ b, 2 * x ∈ AddSubmonoid.closure (A : Set ℕ))
    {S : Finset ℕ} (sub : A ⊆ S) (ht : 2 * t + 1 ∈ S) {j : ℕ} (hj : b ≤ j) :
    2 * (t + j) + 1 ∈ AddSubmonoid.closure (S : Set ℕ) := by
  rw [show 2 * (t + j) + 1 = 2 * t + 1 + 2 * j by omega]
  exact add_mem (coin_in ht) (monotone_coins sub (ha j hj))

lemma high_covered (ha : ∀ x ≥ b, 2 * x ∈ AddSubmonoid.closure (A : Set ℕ))
    {S : Finset ℕ} (sub : A ⊆ S) (ht : 2 * t + 1 ∈ S) :
    ∀ n ≥ 2 * (t + b), n ∈ AddSubmonoid.closure (S : Set ℕ) := by
  intro n hn
  by_cases he : n % 2 = 0
  · rw [show n = 2 * (n / 2) by omega]
    exact monotone_coins sub (ha (n / 2) (by omega))
  · rw [show n = 2 * (t + (n / 2 - t)) + 1 by omega]
    exact far_odd ha sub ht (by omega)

lemma offset_zero (A J : Finset ℕ) (t : ℕ) :
    2 * t + 1 ∈ A ∪ (insert 0 J).image (fun j => 2 * (t+j) + 1) :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_insert_self _ _, rfl⟩)

lemma split_closure (ha : ∀ x ≥ b, 2 * x ∈ AddSubmonoid.closure (A : Set ℕ))
    (ht : b ≤ t) (J : Finset ℕ) (n : ℕ) :
    n ∈ AddSubmonoid.closure ((A ∪ (insert 0 J).image
        (fun j => 2 * (t+j) + 1) : Finset ℕ) : Set ℕ) ↔
    n ∈ AddSubmonoid.closure (A : Set ℕ) ∨
      ∃ j ∈ insert 0 J, ∃ e ∈ AddSubmonoid.closure (A : Set ℕ), n = 2 * (t+j) + 1 + e := by
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem n hn =>
      rcases Finset.mem_union.mp hn with hn | hn
      · exact Or.inl (coin_in hn)
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
        exact Or.inr ⟨j,hj,0,zero_mem _,rfl⟩
    | zero => exact Or.inl (zero_mem _)
    | add x y _ _ hx hy =>
      rcases hx with hx | ⟨j,hj,e,he,rfl⟩ <;>
        rcases hy with hy | ⟨k,hk,f,hf,rfl⟩
      · exact Or.inl (add_mem hx hy)
      · exact Or.inr ⟨k,hk,x+f,add_mem hx hf,by omega⟩
      · exact Or.inr ⟨j,hj,e+y,add_mem he hy,by omega⟩
      · left
        rw [show 2*(t+j)+1+e+(2*(t+k)+1+f) =
          2*(t+j+t+k+1)+(e+f) by omega]
        exact add_mem (ha _ (by omega)) (add_mem he hf)
  · rintro (hn | ⟨j,hj,e,he,rfl⟩)
    · exact monotone_coins Finset.subset_union_left hn
    · exact add_mem (coin_in (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j,hj,rfl⟩))) (monotone_coins Finset.subset_union_left he)

lemma even_mem (he : ∀ n ∈ A, n % 2 = 0)
    (ha : ∀ x ≥ b, 2 * x ∈ AddSubmonoid.closure (A : Set ℕ))
    (ht : b ≤ t) (J : Finset ℕ) {n : ℕ} (hn : n % 2 = 0) :
    n ∈ AddSubmonoid.closure ((A ∪ (insert 0 J).image
        (fun j => 2 * (t+j) + 1) : Finset ℕ) : Set ℕ) ↔
    n ∈ AddSubmonoid.closure (A : Set ℕ) := by
  rw [split_closure ha ht]
  exact or_iff_left (by rintro ⟨j,hj,e,h,eq⟩; have := even_closed he h; omega)

lemma odd_mem (he : ∀ n ∈ A, n % 2 = 0)
    (ha : ∀ x ≥ b, 2 * x ∈ AddSubmonoid.closure (A : Set ℕ))
    (ht : b ≤ t) (J : Finset ℕ) (v : ℕ) :
    2*v+1 ∈ AddSubmonoid.closure ((A ∪ (insert 0 J).image
        (fun j => 2 * (t+j) + 1) : Finset ℕ) : Set ℕ) ↔
    ∃ j ∈ insert 0 J, ∃ e ∈ AddSubmonoid.closure (A : Set ℕ),
      2*v = 2*(t+j) + e := by
  rw [split_closure ha ht, or_iff_right (by intro h; have := even_closed he h; omega)]
  exact ⟨fun ⟨j,hj,e,h,eq⟩ => ⟨j,hj,e,h,by omega⟩,
    fun ⟨j,hj,e,h,eq⟩ => ⟨j,hj,e,h,by omega⟩⟩

lemma smaller_odd (he : ∀ n ∈ A, n % 2 = 0)
    (ha : ∀ x ≥ b, 2 * x ∈ AddSubmonoid.closure (A : Set ℕ))
    (ht : b ≤ t) (J : Finset ℕ) (hu : u < t) :
    Legal (A ∪ (insert 0 J).image (fun j => 2 * (t+j) + 1)) (2*u+1) := by
  refine ⟨by omega, ?_⟩
  rw [odd_mem he ha ht]
  rintro ⟨j,hj,e,h,eq⟩
  omega

end

section

variable {A J : Finset ℕ} {b t u : ℕ}

lemma drop_offsets (ha : ∀ x ≥ b, 2 * x ∈ AddSubmonoid.closure (A : Set ℕ))
    (J : Finset ℕ) (d : ℕ) :
    ∃ K : Finset ℕ, K ⊆ Finset.range b ∧ (b ≤ d → K = ∅) ∧
      ∀ u : ℕ, Lose (insert (2*u+1)
        (A ∪ (insert 0 J).image (fun j => 2*(u+d+j)+1))) ↔
        Lose (A ∪ (insert 0 K).image (fun j => 2*(u+j)+1)) := by
  let K := ((insert 0 J).image (fun j => d+j)).filter (fun i => i < b)
  refine ⟨K, fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, ?_, ?_⟩
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h1
    omega
  intro u
  apply loss_congr
  apply le_antisymm
  · apply AddSubmonoid.closure_le.mpr
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact coin_in (offset_zero A K u)
    rcases Finset.mem_union.mp hx with h | h
    · exact coin_in (Finset.mem_union_left _ h)
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    rw [Nat.add_assoc u d j]
    by_cases lt : d+j < b
    · have key : d+j ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,hj,rfl⟩,lt⟩
      exact coin_in (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨d+j,Finset.mem_insert_of_mem key,rfl⟩))
    · exact far_odd ha Finset.subset_union_left (offset_zero A K u) (by omega)
  · apply AddSubmonoid.closure_le.mpr
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact coin_in (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact coin_in (Finset.mem_insert_self _ _)
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).1
    exact coin_in (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨j,hj,by simp only [Nat.add_assoc]⟩)))

lemma lift_offset (A J : Finset ℕ) (t d : ℕ) :
    insert (2*(t+d)+1) (A ∪ (insert 0 J).image (fun j => 2*(t+j)+1)) =
    A ∪ (insert 0 (insert d J) : Finset ℕ).image (fun j => 2*(t+j)+1) := by
  rw [Finset.insert_comm 0 d]
  ext x
  simp only [Finset.image_insert, Finset.mem_union, Finset.mem_insert]
  exact or_left_comm

lemma lift_even (A J : Finset ℕ) (t n : ℕ) :
    insert n (A ∪ (insert 0 J).image (fun j => 2*(t+j)+1)) =
    insert n A ∪ (insert 0 J).image (fun j => 2*(t+j)+1) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_insert]
  exact or_assoc.symm

lemma move_equation (he : ∀ n ∈ A, n % 2 = 0)
    (ha : ∀ x ≥ b, 2 * x ∈ AddSubmonoid.closure (A : Set ℕ))
    (ht : b ≤ t) (hp : 0 < t) (J : Finset ℕ) :
    Lose (A ∪ (insert 0 J).image (fun j => 2*(t+j)+1)) ↔
    (∀ n, n < 2*b → n%2 = 0 → Legal A n →
      ¬ Lose (insert n A ∪ (insert 0 J).image (fun j => 2*(t+j)+1))) ∧
    (∀ d < b, (¬ ∃ j ∈ insert 0 J, ∃ e ∈ AddSubmonoid.closure (A : Set ℕ), 2*d = 2*j+e) →
      ¬ Lose (A ∪ (insert 0 (insert d J) : Finset ℕ).image (fun j => 2*(t+j)+1))) ∧
    (∀ u, 1 ≤ u → u < t → ¬ Lose (insert (2*u+1)
      (A ∪ (insert 0 J).image (fun j => 2*(t+j)+1)))) := by
  rw [finite_loss (high_covered ha Finset.subset_union_left (offset_zero A J t))]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro n _ hn hlegal
      rw [← lift_even]
      exact h n ⟨hlegal.1, fun bad => hlegal.2 ((even_mem he ha ht J hn).mp bad)⟩ (by omega)
    · intro d _ hd
      rw [← lift_offset]
      apply h (2*(t+d)+1) _ (by omega)
      refine ⟨by omega, fun bad => hd ?_⟩
      obtain ⟨j,hj,e,ho,eq⟩ := (odd_mem he ha ht J (t+d)).mp bad
      exact ⟨j,hj,e,ho,by omega⟩
    · exact fun u hu hlt => h _ (smaller_odd he ha ht J hlt) (by omega)
  · rintro ⟨ev,up,down⟩ n hn hn1
    have pos := hn.1
    have gap := hn.2
    by_cases even : n % 2 = 0
    · have leg : Legal A n := ⟨pos, fun h => gap ((even_mem he ha ht J even).mpr h)⟩
      have small : n < 2*b := by
        by_contra! bad
        apply leg.2
        rw [show n = 2*(n/2) by omega]
        exact ha _ (by omega)
      rw [lift_even]
      exact ev n small even leg
    obtain ⟨u,hu,rfl⟩ : ∃ u, 1 ≤ u ∧ n = 2*u+1 := ⟨n/2,by omega,by omega⟩
    by_cases h : u < t
    · exact down u hu h
    obtain ⟨d,rfl⟩ : ∃ d, u = t+d := ⟨u-t,by omega⟩
    have lt : d < b := Nat.lt_of_not_ge fun big =>
      gap (far_odd ha Finset.subset_union_left (offset_zero A J t) big)
    rw [lift_offset]
    apply up d lt
    rintro ⟨j,hj,e,ho,eq⟩
    exact gap ((odd_mem he ha ht J (t+d)).mpr ⟨j,hj,e,ho,by omega⟩)

end

section

variable {A J : Finset ℕ} {b t s u : ℕ}

lemma bare_board (A : Finset ℕ) (t : ℕ) :
    (A ∪ (insert 0 (∅ : Finset ℕ)).image (fun j => 2*(t+j)+1)) = insert (2*t+1) A := by
  ext n
  simp only [Finset.mem_union, Finset.image_insert, Finset.image_empty, Finset.mem_insert,
    Finset.notMem_empty, or_false, Nat.add_zero]
  exact or_comm

/- The cut at t records whether a losing singleton odd extension has already appeared
   at indices 1 through t. It also records the next b layers for all offset sets.
   Each smaller odd move either sees that first bit or enters one of the b layers. -/
lemma earlier_match (ha : ∀ x ≥ b, 2*x ∈ AddSubmonoid.closure (A : Set ℕ))
    (hist : (∃ u, 1 ≤ u ∧ u ≤ t ∧ Lose (insert (2*u+1) A)) →
      ∃ v, 1 ≤ v ∧ v ≤ s ∧ Lose (insert (2*v+1) A))
    (rows : ∀ k < b, ∀ K : Finset ℕ, K ⊆ Finset.range b →
      Lose (A ∪ (insert 0 K).image (fun j => 2*(t+1+k+j)+1)) →
      Lose (A ∪ (insert 0 K).image (fun j => 2*(s+1+k+j)+1)))
    (J : Finset ℕ) (hu : 1 ≤ u) (lt : u < t+b+1)
    (h : Lose (insert (2*u+1) (A ∪ (insert 0 J).image (fun j => 2*(t+b+1+j)+1)))) :
    ∃ v, 1 ≤ v ∧ v < s+b+1 ∧
      Lose (insert (2*v+1) (A ∪ (insert 0 J).image (fun j => 2*(s+b+1+j)+1))) := by
  by_cases small : u ≤ t
  · obtain ⟨K,_,hk,eq⟩ := drop_offsets ha J (t+b+1-u)
    rw [hk (by omega)] at eq
    have e := eq u
    rw [bare_board, show u+(t+b+1-u) = t+b+1 by omega] at e
    obtain ⟨v,hv,sv,l⟩ := hist ⟨u,hu,small,e.mp h⟩
    obtain ⟨L,_,hl,q⟩ := drop_offsets ha J (s+b+1-v)
    rw [hl (by omega)] at q
    have f := q v
    rw [bare_board, show v+(s+b+1-v) = s+b+1 by omega] at f
    exact ⟨v,hv,by omega,f.mpr l⟩
  · obtain ⟨k,hk,rfl⟩ : ∃ k, k < b ∧ u = t+1+k := ⟨u-(t+1),by omega,by omega⟩
    obtain ⟨K,hK,_,eq⟩ := drop_offsets ha J (b-k)
    have e := eq (t+1+k)
    have f := eq (s+1+k)
    rw [show t+1+k+(b-k) = t+b+1 by omega] at e
    rw [show s+1+k+(b-k) = s+b+1 by omega] at f
    exact ⟨s+1+k,by omega,by omega,f.mpr (rows k hk K hK (e.mp h))⟩

/- Given equality at a cut, use the game equation to extend one layer.
   Insertions within this layer strictly decrease the number of unused indices. -/
lemma next_layer (b t s : ℕ)
    (hist : ∀ A : Finset ℕ, A ⊆ Finset.range (2*b) →
      (∀ n ∈ A, n%2=0) → (∀ x ≥ b, 2*x ∈ AddSubmonoid.closure (A : Set ℕ)) →
      ((∃ u, 1 ≤ u ∧ u ≤ t ∧ Lose (insert (2*u+1) A)) ↔
      (∃ v, 1 ≤ v ∧ v ≤ s ∧ Lose (insert (2*v+1) A))))
    (rows : ∀ k < b, ∀ A K : Finset ℕ, A ⊆ Finset.range (2*b) → K ⊆ Finset.range b →
      (∀ n ∈ A, n%2=0) → (∀ x ≥ b, 2*x ∈ AddSubmonoid.closure (A : Set ℕ)) →
      (Lose (A ∪ (insert 0 K).image (fun j => 2*(t+1+k+j)+1)) ↔
       Lose (A ∪ (insert 0 K).image (fun j => 2*(s+1+k+j)+1))))
    (A J : Finset ℕ) (sub : A ⊆ Finset.range (2*b)) (off : J ⊆ Finset.range b)
    (he : ∀ n ∈ A, n%2=0) (ha : ∀ x ≥ b, 2*x ∈ AddSubmonoid.closure (A : Set ℕ)) :
    Lose (A ∪ (insert 0 J).image (fun j => 2*(t+b+1+j)+1)) ↔
    Lose (A ∪ (insert 0 J).image (fun j => 2*(s+b+1+j)+1)) := by
  generalize h : 3*b - (A.card+J.card) = k
  induction k using Nat.strong_induction_on generalizing A J with
  | h k ih =>
    have ca := Finset.card_le_card sub
    have cj := Finset.card_le_card off
    rw [Finset.card_range] at ca cj
    rw [move_equation he ha (show b ≤ t+b+1 by omega) (by omega),
      move_equation he ha (show b ≤ s+b+1 by omega) (by omega)]
    refine and_congr ?_ (and_congr ?_ ?_)
    · apply forall_congr'
      intro n
      apply forall_congr'
      intro lt
      apply forall_congr'
      intro ev
      apply forall_congr'
      intro leg
      have miss : n ∉ A := fun hm => leg.2 (coin_in hm)
      have sub' : insert n A ⊆ Finset.range (2*b) :=
        Finset.insert_subset (Finset.mem_range.mpr lt) sub
      have sz := Finset.card_le_card sub'
      rw [Finset.card_range, Finset.card_insert_of_notMem miss] at sz
      apply not_congr
      apply ih (3*b-((insert n A).card+J.card)) (by rw [Finset.card_insert_of_notMem miss]; omega)
        _ _ sub' off _ _ rfl
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ev
        · exact he x hx
      · exact fun x hx => monotone_coins (Finset.subset_insert _ A) (ha x hx)
    · apply forall_congr'
      intro d
      apply forall_congr'
      intro lt
      apply forall_congr'
      intro leg
      have miss : d ∉ J := fun hd =>
        leg ⟨d,Finset.mem_insert_of_mem hd,0,zero_mem _,rfl⟩
      have off' : insert d J ⊆ Finset.range b :=
        Finset.insert_subset (Finset.mem_range.mpr lt) off
      have sz := Finset.card_le_card off'
      rw [Finset.card_range, Finset.card_insert_of_notMem miss] at sz
      exact not_congr (ih (3*b-(A.card+(insert d J).card))
        (by rw [Finset.card_insert_of_notMem miss]; omega) _ _ sub off' he ha rfl)
    · constructor
      · intro h v hv lt l
        obtain ⟨u,hu,lt',l'⟩ := earlier_match ha (hist A sub he ha).mpr
          (fun k hk K hK => (rows k hk A K sub hK he ha).mpr) J hv lt l
        exact h u hu lt' l'
      · intro h u hu lt l
        obtain ⟨v,hv,lt',l'⟩ := earlier_match ha (hist A sub he ha).mp
          (fun k hk K hK => (rows k hk A K sub hK he ha).mp) J hu lt l
        exact h v hv lt' l'

end

section

/- Pigeonhole on the complete state of a cut. Each eligible set of even
   generators needs one history bit and b layers of at most 2^b rows. -/
lemma equal_cuts (b : ℕ) :
    ∃ t s : ℕ, t < s ∧ s ≤ (2 * (2 ^ (2^b))^b) ^ (2^(2*b)) ∧
    (∀ A : Finset ℕ, A ⊆ Finset.range (2*b) →
      ((∃ u, 1 ≤ u ∧ u ≤ t ∧ Lose (insert (2*u+1) A)) ↔
       (∃ v, 1 ≤ v ∧ v ≤ s ∧ Lose (insert (2*v+1) A)))) ∧
    (∀ k < b, ∀ A K : Finset ℕ, A ⊆ Finset.range (2*b) → K ⊆ Finset.range b →
      (Lose (A ∪ (insert 0 K).image (fun j => 2*(t+1+k+j)+1)) ↔
       Lose (A ∪ (insert 0 K).image (fun j => 2*(s+1+k+j)+1)))) := by
  classical
  let N : ℕ := (2 * (2 ^ (2^b))^b) ^ (2^(2*b))
  let X := (Finset.range (2*b)).powerset
  let Y := (Finset.range b).powerset
  let F : Fin (N+1) → ↥X → Prop × (Fin b → ↥Y → Prop) := fun t A =>
    (∃ u, 1 ≤ u ∧ u ≤ t.val ∧ Lose (insert (2*u+1) A.val),
     fun k K => Lose (A.val ∪ (insert 0 K.val).image (fun j => 2*(t.val+1+k.val+j)+1)))
  have sz : Fintype.card (↥X → Prop × (Fin b → ↥Y → Prop)) < Fintype.card (Fin (N+1)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_prop,
      Fintype.card_fin, Fintype.card_coe, X, Y, Finset.card_powerset, Finset.card_range, N]
    exact Nat.lt_succ_self _
  obtain ⟨x,y,hxy,h⟩ := Fintype.exists_ne_map_eq_of_card_lt F sz
  obtain ⟨i,j,lt,hh⟩ : ∃ i j : Fin (N+1), i < j ∧ F i = F j := by
    rcases lt_or_gt_of_ne hxy with l | l
    · exact ⟨x,y,l,h⟩
    · exact ⟨y,x,l,h.symm⟩
  refine ⟨i.val,j.val,lt,Nat.le_of_lt_succ j.isLt,?_,?_⟩
  · intro A asub
    exact Iff.of_eq (congrArg Prod.fst (congrFun hh ⟨A,Finset.mem_powerset.mpr asub⟩))
  · intro k hk A K asub ksub
    have heq := congrArg Prod.snd (congrFun hh ⟨A,Finset.mem_powerset.mpr asub⟩)
    exact Iff.of_eq (congrFun (congrFun heq ⟨k,hk⟩) ⟨K,Finset.mem_powerset.mpr ksub⟩)

lemma prefix_succ (A : Finset ℕ) (t : ℕ) :
    (∃ u, 1 ≤ u ∧ u ≤ t+1 ∧ Lose (insert (2*u+1) A)) ↔
    (∃ u, 1 ≤ u ∧ u ≤ t ∧ Lose (insert (2*u+1) A)) ∨
    Lose (insert (2*(t+1)+1) A) := by
  constructor
  · rintro ⟨u,h1,h2,h3⟩
    rcases Nat.eq_or_lt_of_le h2 with rfl | h
    · exact Or.inr h3
    · exact Or.inl ⟨u,h1,by omega,h3⟩
  · rintro (⟨u,h1,h2,h3⟩ | h)
    · exact ⟨u,h1,by omega,h3⟩
    · exact ⟨t+1,by omega,le_rfl,h⟩

/- This implication can be used with a concrete period pair. It does not
   need the much larger pigeonhole bound. -/
lemma repeat_cut (b t s : ℕ) (hb : 0 < b)
    (hist : ∀ A : Finset ℕ, A ⊆ Finset.range (2*b) →
      (∀ n ∈ A, n%2=0) → (∀ x ≥ b, 2*x ∈ AddSubmonoid.closure (A : Set ℕ)) →
      ((∃ u, 1 ≤ u ∧ u ≤ t ∧ Lose (insert (2*u+1) A)) ↔
       (∃ v, 1 ≤ v ∧ v ≤ s ∧ Lose (insert (2*v+1) A))))
    (rows : ∀ k < b, ∀ A K : Finset ℕ, A ⊆ Finset.range (2*b) → K ⊆ Finset.range b →
      (∀ n ∈ A, n%2=0) → (∀ x ≥ b, 2*x ∈ AddSubmonoid.closure (A : Set ℕ)) →
      (Lose (A ∪ (insert 0 K).image (fun j => 2*(t+1+k+j)+1)) ↔
       Lose (A ∪ (insert 0 K).image (fun j => 2*(s+1+k+j)+1)))) (r : ℕ) :
    (∀ A : Finset ℕ, A ⊆ Finset.range (2*b) →
      (∀ n ∈ A, n%2=0) → (∀ x ≥ b, 2*x ∈ AddSubmonoid.closure (A : Set ℕ)) →
      ((∃ u, 1 ≤ u ∧ u ≤ t+r ∧ Lose (insert (2*u+1) A)) ↔
       (∃ v, 1 ≤ v ∧ v ≤ s+r ∧ Lose (insert (2*v+1) A)))) ∧
    (∀ k < b, ∀ A K : Finset ℕ, A ⊆ Finset.range (2*b) → K ⊆ Finset.range b →
      (∀ n ∈ A, n%2=0) → (∀ x ≥ b, 2*x ∈ AddSubmonoid.closure (A : Set ℕ)) →
      (Lose (A ∪ (insert 0 K).image (fun j => 2*(t+r+1+k+j)+1)) ↔
       Lose (A ∪ (insert 0 K).image (fun j => 2*(s+r+1+k+j)+1)))) := by
  induction r with
  | zero => exact ⟨hist,rows⟩
  | succ r ih =>
    rw [← Nat.add_assoc t r 1, ← Nat.add_assoc s r 1]
    constructor
    · intro A asub he ha
      have one := ih.2 0 hb A ∅ asub (Finset.empty_subset _) he ha
      rw [Nat.add_zero (t+r+1), Nat.add_zero (s+r+1), bare_board, bare_board] at one
      rw [prefix_succ, prefix_succ]
      exact or_congr (ih.1 A asub he ha) one
    · intro k hk A K asub ksub he ha
      by_cases sm : k+1 < b
      · rw [show t+r+1+1+k = t+r+1+(k+1) by omega,
            show s+r+1+1+k = s+r+1+(k+1) by omega]
        exact ih.2 (k+1) sm A K asub ksub he ha
      · rw [show t+r+1+1+k = t+r+b+1 by omega,
            show s+r+1+1+k = s+r+b+1 by omega]
        exact next_layer b (t+r) (s+r) ih.1 ih.2 A K asub ksub he ha

lemma short_odd_witness {b : ℕ} (hb : 0 < b) (A : Finset ℕ) (sub : A ⊆ Finset.range (2*b))
    (he : ∀ n ∈ A, n%2=0) (ha : ∀ x ≥ b, 2*x ∈ AddSubmonoid.closure (A : Set ℕ))
    (h : ∃ u, 1 ≤ u ∧ Lose (insert (2*u+1) A)) :
    ∃ v, 1 ≤ v ∧ v ≤ (2 * (2 ^ (2^b))^b) ^ (2^(2*b)) ∧ Lose (insert (2*v+1) A) := by
  classical
  obtain ⟨t,s,lt,bound,hist,rows⟩ := equal_cuts b
  obtain ⟨hu,hl⟩ := Nat.find_spec h
  by_cases small : Nat.find h ≤ s
  · exact ⟨_,hu,small.trans bound,hl⟩
  have same := (repeat_cut b t s hb (fun B d _ _ => hist B d)
    (fun k hk B K d f _ _ => rows k hk B K d f) (Nat.find h - s)).1 A sub he ha
  obtain ⟨v,hv,vlt,l⟩ := same.mpr ⟨_,hu,by omega,hl⟩
  have := Nat.find_min' h ⟨hv,l⟩
  omega

end

section

/- The finite board has one special rule. While no odd coin has appeared
   it permits odd moves only up to 2*N+1. After the first odd move the
   usual rule resumes. No move at or beyond M is needed in either phase. -/
lemma finite_board_sound {b N M : ℕ} (hb : 0 < b)
    (hN : (2 * (2 ^ (2^b))^b) ^ (2^(2*b)) ≤ N)
    (hM : 2*(N+b)+1 < M) (B : Finset ℕ)
    (sub : B ⊆ Finset.range (2*b))
    (he : (∀ n ∈ B, n%2=0) ∨ ∃ u ≤ N, 2*u+1 ∈ B)
    (ha : ∀ x ≥ b, 2*x ∈ AddSubmonoid.closure (B : Set ℕ))
    (L : Finset (Finset ℕ))
    (table : ∀ A : Finset ℕ, A ⊆ Finset.range M → B ⊆ A →
      (A ∈ L ↔ ∀ n < M, Legal A n → n ≠ 1 →
        (n%2=0 ∨ n ≤ 2*N+1 ∨ ∃ v ≤ N, 2*v+1 ∈ A) → insert n A ∉ L)) :
    (B ∈ L → Lose B) ∧ (B ∉ L → Win B) := by
  suffices aux : ∀ A : Finset ℕ, A ⊆ Finset.range M → B ⊆ A →
      ((A ⊆ Finset.range (2*b) ∧ ∀ n ∈ A, n%2=0) ∨ ∃ u ≤ N, 2*u+1 ∈ A) →
      (A ∈ L → Lose A) ∧ (A ∉ L → Win A) by
    exact aux B (sub.trans (Finset.range_mono (by omega))) (Finset.Subset.refl _)
      (he.imp_left (fun e => ⟨sub,e⟩))
  intro A asub ba shape
  generalize h : M - A.card = k
  induction k using Nat.strong_induction_on generalizing A with
  | h k ih =>
    have cover : ∀ x ≥ b, 2*x ∈ AddSubmonoid.closure (A : Set ℕ) :=
      fun x hx => monotone_coins ba (ha x hx)
    have small : ∀ n, Legal A n → n%2=0 → n < 2*b := by
      intro n hn ev
      by_contra! bad
      apply hn.2
      rw [show n = 2*(n/2) by omega]
      exact cover _ (by omega)
    have child : ∀ n < M, Legal A n →
        (n%2=0 ∨ n ≤ 2*N+1 ∨ ∃ v ≤ N, 2*v+1 ∈ A) →
        (insert n A ∈ L → Lose (insert n A)) ∧ (insert n A ∉ L → Win (insert n A)) := by
      intro n lt hn cap
      have sub' := Finset.insert_subset (Finset.mem_range.mpr lt) asub
      have sz := Finset.card_le_card sub'
      have miss : n ∉ A := fun e => hn.2 (coin_in e)
      rw [Finset.card_range, Finset.card_insert_of_notMem miss] at sz
      apply ih (M - (insert n A).card)
        (by rw [Finset.card_insert_of_notMem miss]; omega)
        _ sub' (ba.trans (Finset.subset_insert _ _)) _ rfl
      by_cases odd : ∃ v ≤ N, 2*v+1 ∈ A
      · obtain ⟨v,hv,m⟩ := odd
        exact Or.inr ⟨v,hv,Finset.mem_insert_of_mem m⟩
      obtain ⟨sa,ea⟩ := shape.resolve_right odd
      by_cases ev : n%2=0
      · left
        refine ⟨Finset.insert_subset (Finset.mem_range.mpr (small n hn ev)) sa,?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact ev
        · exact ea _ hy
      have le := (cap.resolve_left ev).resolve_right odd
      exact Or.inr ⟨n/2,by omega,Finset.mem_insert.mpr (Or.inl (by omega))⟩
    constructor
    · intro mem
      have answer : ∀ n < M, Legal A n → n ≠ 1 →
          (n%2=0 ∨ n ≤ 2*N+1 ∨ ∃ v ≤ N, 2*v+1 ∈ A) → Win (insert n A) :=
        fun n lt hn safe cap => (child n lt hn cap).2
          ((table A asub ba).mp mem n lt hn safe cap)
      apply Lose.intro
      intro n hn safe
      by_cases ev : n%2=0
      · exact answer n (lt_trans (small n hn ev) (by omega)) hn safe (Or.inl ev)
      by_cases lim : n ≤ 2*N+1
      · exact answer n (by omega) hn safe (Or.inr (Or.inl lim))
      rcases shape with ⟨sa,ea⟩ | ⟨v,hv,hvA⟩
      · have eq : n = 2*(n/2)+1 := by omega
        have oddA : 2*(n/2)+1 ∈ insert n A := Finset.mem_insert.mpr (Or.inl eq.symm)
        refine (finite_total (high_covered cover (Finset.subset_insert n A) oddA)).resolve_right ?_
        intro bad
        have atN : Lose (insert (2*(n/2)+1) A) := by rwa [← eq]
        obtain ⟨v,pv,vb,lv⟩ := short_odd_witness hb A sa ea cover ⟨n/2,by omega,atN⟩
        have legal : Legal A (2*v+1) :=
          ⟨by omega, fun m => by have := even_closed ea m; omega⟩
        exact incompatible lv (answer _ (by omega) legal (by omega) (Or.inr (Or.inl (by omega))))
      · have lt : n < M := Nat.lt_of_not_ge fun bad =>
          hn.2 (high_covered cover (Finset.Subset.refl A) hvA n (by omega))
        exact answer n lt hn safe (Or.inr (Or.inr ⟨v,hv,hvA⟩))
    · intro missing
      by_contra lose
      apply missing
      apply (table A asub ba).mpr
      intro n lt hn safe cap hm
      exact lose (Win.intro A n hn safe ((child n lt hn cap).1 hm))

lemma even_pair_conductor {q : ℕ} (hq : 1 ≤ q) (odd : q%2=1) (x : ℕ) (hx : 8*q+1 ≤ x) :
    2*x ∈ AddSubmonoid.closure (({16,2*q} : Finset ℕ) : Set ℕ) := by
  rw [Finset.coe_pair, AddSubmonoid.mem_closure_pair]
  by_cases one : q=1
  · subst q
    exact ⟨0,x,by simp [smul_eq_mul, Nat.mul_comm]⟩
  have cp : Nat.Coprime 8 q :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)).pow_left 3
  have h := (frobeniusNumber_iff.mp (frobeniusNumber_pair cp (by decide) (by omega))).2
    x (by omega)
  obtain ⟨a,c,eq⟩ := (AddSubmonoid.mem_closure_pair 8 q x).mp h
  refine ⟨a,c,?_⟩
  simp only [smul_eq_mul] at eq ⊢
  rw [← eq]
  ring

end

section

/- Hutchings's classical ender argument. If the last gap f does not win,
   the opponent's answer to f also wins when played immediately. -/
lemma ender {A : Finset ℕ} {f : ℕ}
    (hf : 1 < f) (gap : f ∉ AddSubmonoid.closure (A : Set ℕ))
    (high : ∀ x > f, x ∈ AddSubmonoid.closure (A : Set ℕ))
    (symm : ∀ x ≤ f, x ∉ AddSubmonoid.closure (A : Set ℕ) →
      f-x ∈ AddSubmonoid.closure (A : Set ℕ)) : Win A := by
  have bound : ∀ x ≥ f+1, x ∈ AddSubmonoid.closure ((insert f A : Finset ℕ) : Set ℕ) :=
    fun x hx => monotone_coins (Finset.subset_insert _ _) (high x hx)
  rcases finite_total bound with w | l
  · cases w with
    | intro _ x leg safe q =>
      have hx : x ∉ AddSubmonoid.closure (A : Set ℕ) :=
        fun h => leg.2 (monotone_coins (Finset.subset_insert _ _) h)
      have small : x ≤ f := le_of_not_gt fun h => hx (high x h)
      apply Win.intro A x ⟨leg.1,hx⟩ safe
      rw [Finset.insert_comm] at q
      apply transport_loss q
      apply le_antisymm
      · apply AddSubmonoid.closure_le.mpr
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · have h := monotone_coins (Finset.subset_insert x A) (symm x small hx)
          exact (Nat.sub_add_cancel small) ▸ add_mem h (coin_in (Finset.mem_insert_self _ _))
        · exact coin_in hz
      · exact monotone_coins (Finset.subset_insert _ _)
  · exact Win.intro A f ⟨by omega,gap⟩ (by omega) l

/- Adding 16n to a gap produces a representation by 16 and n.
   Both coefficients are small or one could remove 16n again. Complement
   both coefficients inside the rectangle to represent the reflected gap. -/
lemma opening_odd (n : ℕ) (hn : 1 < n) (odd : n%2=1) : Win (insert n {16}) := by
  rw [Finset.pair_comm]
  have cop : Nat.Coprime 16 n :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)).pow_left 4
  let f := 16*n-16-n
  have sq : FrobeniusNumber f (({16,n} : Finset ℕ) : Set ℕ) := by
    rw [Finset.coe_pair]
    exact frobeniusNumber_pair cop (by decide) hn
  obtain ⟨gap,high⟩ := frobeniusNumber_iff.mp sq
  apply ender (f := f) (by unfold f; omega) gap high
  intro x _ hx
  have rep := high (x+16*n) (by unfold f; omega)
  rw [Finset.coe_pair, AddSubmonoid.mem_closure_pair] at hx rep ⊢
  obtain ⟨a,c,eq⟩ := rep
  simp only [smul_eq_mul] at eq hx ⊢
  have smallA : a < n := by
    by_contra! h
    exact hx ⟨a-n,c,by rw [Nat.sub_mul]; omega⟩
  have smallC : c < 16 := by
    by_contra! h
    have hcn := Nat.mul_le_mul_right n h
    exact hx ⟨a,c-16,by rw [Nat.sub_mul]; omega⟩
  refine ⟨n-1-a,15-c,?_⟩
  unfold f
  have sc := Nat.mul_le_mul_right n (show c ≤ 15 by omega)
  simp only [Nat.sub_mul]
  omega

end

section

/- Any position containing 16 and a coin not divisible by four has a
   finite certificate. This also works when more coins have been named. -/
lemma escape_bound (B : Finset ℕ) (h16 : 16 ∈ B)
    {n : ℕ} (hn : n ∈ B) (hs : 1 < n) (exit : n%4 ≠ 0) :
    ∀ x ≥ 8 * B.sup id + 1, 2*x ∈ AddSubmonoid.closure (B : Set ℕ) := by
  have le : n ≤ B.sup id := Finset.le_sup (f := id) hn
  intro x hx
  have sub : ({16,n} : Finset ℕ) ⊆ B := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact h16
    · exact hn
  apply monotone_coins sub
  by_cases ev : n%2=0
  · obtain ⟨q,rfl⟩ : ∃ q, n = 2*q := ⟨n/2,by omega⟩
    exact even_pair_conductor (by omega) (by omega) x (by omega)
  · have cp : Nat.Coprime 16 n :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))).pow_left 4
    rw [Finset.coe_pair]
    exact (frobeniusNumber_iff.mp (frobeniusNumber_pair cp (by decide) hs)).2 _ (by omega)

lemma escape_correct (B : Finset ℕ) (h16 : 16 ∈ B)
    {n : ℕ} (hn : n ∈ B) (hs : 1 < n) (exit : n%4 ≠ 0) :
    let b := 8 * B.sup id + 1
    let N := b + (2 * (2 ^ (2^b))^b) ^ (2^(2*b))
    let M := 2*(N+b)+2
    ∀ L : Finset (Finset ℕ),
      (∀ A : Finset ℕ, A ⊆ Finset.range M → B ⊆ A →
        (A ∈ L ↔ ∀ n < M, Legal A n → n ≠ 1 →
          (n%2=0 ∨ n ≤ 2*N+1 ∨ ∃ v ≤ N, 2*v+1 ∈ A) → insert n A ∉ L)) →
      (B ∈ L → Lose B) ∧ (B ∉ L → Win B) := by
  intro b N M L table
  have sub : B ⊆ Finset.range (2*b) := by
    intro x hx
    have le : x ≤ B.sup id := Finset.le_sup (f := id) hx
    apply Finset.mem_range.mpr
    unfold b
    omega
  have hb : 0 < b := Nat.zero_lt_succ _
  have hnB : b ≤ N := Nat.le_add_right _ _
  refine finite_board_sound (b := b) (N := N) (M := M) hb (Nat.le_add_left _ _)
    (Nat.lt_succ_self _) B sub ?_ (escape_bound B h16 hn hs exit) L table
  by_cases even : ∀ a ∈ B, a%2=0
  · exact Or.inl even
  push Not at even
  obtain ⟨a,ha,ne⟩ := even
  have lt := Finset.mem_range.mp (sub ha)
  exact Or.inr ⟨a/2,by omega,by rwa [show 2*(a/2)+1 = a by omega]⟩

/- A legal insertion strictly enlarges the generated additive submonoid.
   Use Mathlib's Noetherian structure on the naturals. -/
lemma coin_induction (Q : Finset ℕ → Prop)
    (step : ∀ A, (∀ n, Legal A n → n ≠ 1 → Q (insert n A)) → Q A) (A : Finset ℕ) : Q A := by
  let f := fun S : Finset ℕ =>
    AddSubmonoid.toNatSubmodule (AddSubmonoid.closure (S : Set ℕ))
  have wf := InvImage.wf f (IsNoetherian.wf (inferInstance : IsNoetherian ℕ ℕ))
  refine wf.induction (C := Q) A ?_
  intro S ih
  apply step
  intro n h _
  apply ih (insert n S)
  change f S < f (insert n S)
  apply AddSubmonoid.toNatSubmodule.strictMono
  exact lt_of_le_not_ge (monotone_coins (Finset.subset_insert n S))
    (fun le => h.2 (le (coin_in (Finset.mem_insert_self n S))))

end

section

/- The positions reached by a reply congruent to two modulo four.
   L marks the losing vertices of a finite, explicitly truncated game.
   The starting vertex must be outside that set. -/
def H1 : Prop :=
  ∀ q : ℕ, q%2=1 →
    let B : Finset ℕ := {16,2*q}
    let b := 8 * B.sup id + 1
    let N := b + (2 * (2 ^ (2^b))^b) ^ (2^(2*b))
    let M := 2*(N+b)+2
    ∃ L : Finset (Finset ℕ), B ∉ L ∧
      ∀ A : Finset ℕ, A ⊆ Finset.range M → B ⊆ A →
        (A ∈ L ↔ ∀ n < M, Legal A n → n ≠ 1 →
          (n%2=0 ∨ n ≤ 2*N+1 ∨ ∃ v ≤ N, 2*v+1 ∈ A) → insert n A ∉ L)

/- The game on multiples of four, with a finite game at each exit.
   K is required only on the positions in this game and the immediate
   exit positions. Only its values on the multiples of four are recursive. -/
def H2 : Prop :=
  ∃ K : Set (Finset ℕ),
    (∀ y : ℕ, y%4=0 → y%16 ≠ 0 → insert y {16} ∉ K) ∧
    ∀ S : Finset ℕ, 16 ∈ S → (∃ y ∈ S, y%4=0 ∧ y%16 ≠ 0) → (∀ y ∈ S, y%4=0) →
      (S ∈ K ↔ ∀ n, Legal S n → n ≠ 1 → insert n S ∉ K) ∧
      ∀ x : ℕ, Legal S x → x ≠ 1 → x%4 ≠ 0 →
        let B := insert x S
        let b := 8 * B.sup id + 1
        let N := b + (2 * (2 ^ (2^b))^b) ^ (2^(2*b))
        let M := 2*(N+b)+2
        ∃ L : Finset (Finset ℕ), (B ∈ K ↔ B ∈ L) ∧
          ∀ A : Finset ℕ, A ⊆ Finset.range M → B ⊆ A →
            (A ∈ L ↔ ∀ n < M, Legal A n → n ≠ 1 →
              (n%2=0 ∨ n ≤ 2*N+1 ∨ ∃ v ≤ N, 2*v+1 ∈ A) → insert n A ∉ L)

lemma opening_two (h : H1) (q : ℕ) (odd : q%2=1) : Win (insert (2*q) {16}) := by
  rw [Finset.pair_comm]
  obtain ⟨L,out,table⟩ := h q odd
  exact (escape_correct {16,2*q} (by simp) (n := 2*q) (by simp) (by omega) (by omega)
    L table).2 out

lemma opening_four (h : H2) (n : ℕ) (div : n%4=0) (miss : n%16 ≠ 0) :
    Win (insert n {16}) := by
  obtain ⟨K,initial,eqn⟩ := h
  let Q := fun S : Finset ℕ =>
    16 ∈ S → (∃ y ∈ S, y%4=0 ∧ y%16 ≠ 0) → (∀ y ∈ S, y%4=0) →
      (S ∈ K → Lose S) ∧ (S ∉ K → Win S)
  have all : ∀ S, Q S := by
    apply coin_induction
    intro S ih h16 seen core
    obtain ⟨law,edge⟩ := eqn S h16 seen core
    have child : ∀ x, Legal S x → x ≠ 1 →
        (insert x S ∈ K → Lose (insert x S)) ∧ (insert x S ∉ K → Win (insert x S)) := by
      intro x hx safe
      have keep : 16 ∈ insert x S := Finset.mem_insert_of_mem h16
      by_cases same : x%4=0
      · apply ih x hx safe keep
        · obtain ⟨y,m,p,q⟩ := seen
          exact ⟨y, Finset.mem_insert_of_mem m,p,q⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact same
          · exact core _ hy
      · obtain ⟨L,consistent,table⟩ := edge x hx safe same
        have hw := escape_correct (insert x S) keep (Finset.mem_insert_self x S)
          (by have := hx.1; omega) same L table
        exact ⟨fun y => hw.1 (consistent.mp y),fun y => hw.2 (fun z => y (consistent.mpr z))⟩
    constructor
    · intro inside
      exact Lose.intro S (fun x hx safe => (child x hx safe).2 (law.mp inside x hx safe))
    · intro outside
      by_contra bad
      apply outside
      exact law.mpr fun x hx safe mem =>
        bad (Win.intro S x hx safe ((child x hx safe).1 mem))
  have core : ∀ y ∈ insert n ({16} : Finset ℕ), y%4=0 := by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact div
    · decide
  exact (all _ (by simp) ⟨n,Finset.mem_insert_self _ _,div,miss⟩ core).2 (initial n div miss)

theorem main : H1 → H2 → type_of% @OMA.S_sylver_coinage_16.main := by
  intro h1 h2
  apply Lose.intro
  intro n legal safe
  have pos := legal.1
  by_cases odd : n%2=1
  · exact opening_odd _ (by omega) odd
  by_cases div : n%4=0
  · apply opening_four h2 n div
    intro h
    obtain ⟨k,hk⟩ := Nat.dvd_iff_mod_eq_zero.mpr h
    apply legal.2
    rw [hk, Nat.mul_comm]
    exact (smul_eq_mul k 16) ▸ (AddSubmonoid.closure (({16} : Finset ℕ) : Set ℕ)).nsmul_mem
      (coin_in (Finset.mem_singleton_self 16)) k
  · obtain ⟨q,eq,hq⟩ : ∃ q, n = 2*q ∧ q%2=1 := ⟨n/2,by omega,by omega⟩
    rw [eq]
    exact opening_two h1 _ hq

end

end OMA.R_sylver_coinage_16_R2

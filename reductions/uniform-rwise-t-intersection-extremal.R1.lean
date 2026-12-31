import OMAStatements.S_uniform_rwise_t_intersection_extremal
import Mathlib

/-!
Credit: @grosslynne397-ai
Source: Frankl's uniform conjecture in Section 1 of Yulai Ma, arXiv:2612.29659.
Statement by @cenyejinxi.

This reduction proves the compression and prefix certificate in H1. It leaves H2,
the cardinal bound on shifted families of paths satisfying an additive test, open.

The certificate proof uses no matching theorem. Among tuples without a witness,
minimize total weight. If coordinate i is not common but i+1 is, lower i+1 to i in
one row missing i. Only the prefix ending at i can make the cost worse when
lifting a certificate back. Extending it by the common coordinate absorbs that
unit of cost. Thus the common coordinates of a minimal bad tuple form a prefix,
already a witness. Repeating one row shows that it belongs to a candidate family.
-/

namespace OMA.R_uniform_rwise_t_intersection_extremal_R1
open Finset OMA.S_uniform_rwise_t_intersection_extremal

lemma singleton_shift_eq {n : ℕ} {i j : Fin n} {A : Finset (Fin n)} (hij : i < j)
    (hi : i ∉ A) (hj : j ∈ A) :
    UV.compress {i} {j} A = insert i (A.erase j) := by
  have hd : Disjoint ({i} : Finset (Fin n)) A := disjoint_singleton_left.mpr hi
  have hs : ({j} : Finset (Fin n)) ≤ A := singleton_subset_iff.mpr hj
  rw [UV.compress_of_disjoint_of_le hd hs, sup_eq_union, union_singleton,
    sdiff_singleton_eq_erase, erase_insert_of_ne hij.ne]

/-- For a tuple with at least one new member, lift every new member to its preimage.
For a retained member lift to its compression, which also belongs to the original family.
Then swapping the two coordinates embeds the old intersection into the new one. -/
lemma shift_preserves_rwise {n r t : ℕ} {F : Finset (Finset (Fin n))}
    (hh : IsRWiseTIntersecting n r t F) {i j : Fin n} (hij : i < j) :
    IsRWiseTIntersecting n r t (UV.compression {i} {j} F) := by
  classical
  intro G hG
  by_cases hold : ∀ z, G z ∈ F
  · exact hh G hold
  obtain ⟨a, ha⟩ := not_forall.mp hold
  have lift : ∀ z, ∃ X ∈ F, (G z ∉ F → i ∉ X) ∧ (j ∈ X → i ∈ G z) ∧
      ∀ x ∈ X, x ≠ i → x ≠ j → x ∈ G z := by
    intro z
    rcases UV.mem_compression.mp (hG z) with ⟨ho, hc⟩ | ⟨hn, X, hx, he⟩
    · refine ⟨_, hc, fun hn => (hn ho).elim, ?_, ?_⟩
      · intro hj
        by_contra hi
        unfold UV.compress at hj
        split at hj
        · exact (mem_sdiff.mp hj).2 (mem_singleton_self _)
        · rename_i h
          exact h ⟨disjoint_singleton_left.mpr hi, singleton_subset_iff.mpr hj⟩
      · intro x hxi hne _
        unfold UV.compress at hxi
        split at hxi
        · rw [sup_eq_union] at hxi
          exact (mem_union.mp (mem_sdiff.mp hxi).1).resolve_right
            (fun h => hne (mem_singleton.mp h))
        · exact hxi
    · have hmove : Disjoint ({i} : Finset (Fin n)) X ∧ ({j} : Finset (Fin n)) ≤ X := by
        by_contra nh
        rw [UV.compress, if_neg nh] at he
        exact hn (he ▸ hx)
      have hi := disjoint_singleton_left.mp hmove.1
      have hj := singleton_subset_iff.mp hmove.2
      rw [singleton_shift_eq hij hi hj] at he
      refine ⟨X, hx, fun _ => hi, ?_, ?_⟩
      · intro _
        rw [← he]
        exact mem_insert_self _ _
      · intro x hm _ hne
        rw [← he]
        exact mem_insert_of_mem (mem_erase.mpr ⟨hne, hm⟩)
  choose X hX hmiss hjump hkeep using lift
  refine (hh X hX).trans (card_le_card_of_injOn (Equiv.swap i j) ?_
    (Equiv.swap i j).injective.injOn)
  intro x hx
  have hall := (mem_filter.mp hx).2
  have hxi : x ≠ i := by
    rintro rfl
    exact hmiss a ha (hall a)
  refine mem_filter.mpr ⟨mem_univ _, fun z => ?_⟩
  by_cases hxj : x = j
  · subst x
    rw [Equiv.swap_apply_right]
    exact hjump z (hall z)
  · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
    exact hkeep z _ (hall z) hxi hxj

/-- Minimize the sum of all labels in all members among families with the same
size, uniformity and intersection condition. Each nontrivial shift decreases it. -/
theorem compress_uniform {n k r t : ℕ} (F : Finset (Finset (Fin n)))
    (hu : F ⊆ powersetCard k (univ : Finset (Fin n))) (hh : IsRWiseTIntersecting n r t F) :
    ∃ C : Finset (Finset (Fin n)), C.card = F.card ∧
      C ⊆ powersetCard k (univ : Finset (Fin n)) ∧ IsRWiseTIntersecting n r t C ∧
      ∀ A ∈ C, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → insert i (A.erase j) ∈ C := by
  classical
  let w : Finset (Fin n) → ℕ := fun B => ∑ x ∈ B, x.val
  let D := (univ : Finset (Finset (Finset (Fin n)))).filter (fun C =>
    C.card = F.card ∧ C ⊆ powersetCard k univ ∧ IsRWiseTIntersecting n r t C)
  have hd : F ∈ D := mem_filter.mpr ⟨mem_univ _, rfl, hu, hh⟩
  obtain ⟨C, hC, hmin⟩ := D.exists_min_image (fun C => ∑ A ∈ C, w A) ⟨F, hd⟩
  obtain ⟨he, hk, ht⟩ := (mem_filter.mp hC).2
  refine ⟨C, he, hk, ht, ?_⟩
  intro A hA i j hij hi hj
  by_contra hbad
  have hD : UV.compression {i} {j} C ∈ D := by
    refine mem_filter.mpr ⟨mem_univ _, (UV.card_compression _ _ _).trans he, ?_,
      shift_preserves_rwise ht hij⟩
    intro B hb
    rcases UV.mem_compression.mp hb with ⟨hb', _⟩ | ⟨_, X, hx, rfl⟩
    · exact hk hb'
    · refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
      rw [UV.card_compress (by simp : ({i} : Finset (Fin n)).card = ({j} : Finset (Fin n)).card)]
      exact (mem_powersetCard.mp (hk hx)).2
  refine (not_lt_of_ge (hmin _ hD)) ?_
  have hmoved : {B ∈ C | UV.compress {i} {j} B ∉ C}.Nonempty :=
    ⟨A, mem_filter.mpr ⟨hA, by rwa [singleton_shift_eq hij hi hj]⟩⟩
  change ∑ B ∈ UV.compression {i} {j} C, w B < ∑ B ∈ C, w B
  rw [UV.compression, sum_union UV.compress_disjoint, filter_image, sum_image UV.compress_injOn,
    ← sum_filter_add_sum_filter_not C (fun B => UV.compress {i} {j} B ∈ C) w,
    add_lt_add_iff_left]
  refine sum_lt_sum_of_nonempty hmoved fun B hB => ?_
  obtain ⟨hb, hnot⟩ := mem_filter.mp hB
  have hmove : Disjoint ({i} : Finset (Fin n)) B ∧ ({j} : Finset (Fin n)) ≤ B := by
    by_contra nh
    rw [UV.compress, if_neg nh] at hnot
    exact hnot hb
  have hbi := disjoint_singleton_left.mp hmove.1
  have hbj := singleton_subset_iff.mp hmove.2
  change (∑ x ∈ UV.compress {i} {j} B, x.val) < ∑ x ∈ B, x.val
  rw [singleton_shift_eq hij hbi hbj, sum_insert (fun h => hbi (mem_of_mem_erase h)),
    ← add_sum_erase B Fin.val hbj]
  rw [add_lt_add_iff_right]
  exact hij

namespace PrefixWitness

lemma weight_drop {n : ℕ} {A : Finset (Fin n)} {i j : Fin n}
    (hi : i ∉ A) (hj : j ∈ A) (hij : i.val + 1 = j.val) :
    (∑ x ∈ insert i (A.erase j), x.val) < ∑ x ∈ A, x.val := by
  rw [sum_insert (by simp [hi])]
  have h := sum_erase_add A (fun x : Fin n => x.val) hj
  omega

lemma downward {n : ℕ} (C : Finset (Fin n))
    (h : ∀ i j : Fin n, i.val + 1 = j.val → j ∈ C → i ∈ C)
    {i j : Fin n} (hij : i ≤ j) (hj : j ∈ C) : i ∈ C := by
  suffices aux : ∀ d : ℕ, ∀ y : Fin n, y.val = i.val + d → y ∈ C → i ∈ C by
    exact aux (j.val-i.val) j (by omega) hj
  intro d
  induction d with
  | zero =>
    intro y he hy
    have : y = i := Fin.ext (by omega)
    exact this ▸ hy
  | succ d ih =>
    intro y he hy
    let z : Fin n := ⟨i.val + d, by omega⟩
    exact ih z rfl (h z y (by dsimp [z]; omega) hy)

lemma transport_cost {n : ℕ} {A : Finset (Fin n)} {i j : Fin n}
    (hj : j ∈ A) (step : i.val + 1 = j.val) (m : ℕ) :
    (initialSegment n m \ A).card ≤
      (initialSegment n m \ insert i (A.erase j)).card +
        (if m = j.val then 1 else 0) := by
  let P := initialSegment n m
  let U := P \ A
  let V := P \ insert i (A.erase j)
  have keep : U.erase i ⊆ V := by
    intro x hx
    obtain ⟨hxi,hx⟩ := mem_erase.mp hx
    obtain ⟨hp,ha⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hp, fun hh => ha
      (mem_of_mem_erase ((mem_insert.mp hh).resolve_left hxi))⟩
  change U.card ≤ V.card + _
  by_cases he : i ∈ U
  · have hU := card_erase_add_one he
    by_cases hm : m = j.val
    · rw [if_pos hm]
      exact hU ▸ Nat.add_le_add_right (card_le_card keep) 1
    · have hlt : i.val < m := (mem_filter.mp (mem_sdiff.mp he).1).2
      have hv : j ∈ V := by
        have hji : j ≠ i := by intro e; subst i; omega
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, ?_⟩
        simp [hji]
      have hne : j ∉ U.erase i :=
        fun h => (mem_sdiff.mp (mem_of_mem_erase h)).2 hj
      have hlt' := card_lt_card (show U.erase i ⊂ V from
        ⟨keep, fun h => hne (h hv)⟩)
      omega
  · rw [erase_eq_of_notMem he] at keep
    exact (card_le_card keep).trans (Nat.le_add_right _ _)

lemma cost_extend {n : ℕ} (A : Finset (Fin n)) (j : Fin n) (hj : j ∈ A) :
    initialSegment n (j.val+1) \ A = initialSegment n j.val \ A := by
  ext x
  simp only [mem_sdiff,initialSegment,mem_filter,mem_univ,true_and]
  by_cases h : x ∈ A
  · simp [h]
  · have he : x.val ≠ j.val := fun e => h ((Fin.ext e).symm ▸ hj)
    simp only [h,not_false_eq_true,and_true]
    omega

lemma lower_tuple {n r t : ℕ} {G H : Fin r → Finset (Fin n)} {a : Fin r}
    {i j : Fin n} (step : i.val + 1 = j.val) (hj : ∀ b, j ∈ G b)
    (ha : H a = insert i ((G a).erase j)) (hne : ∀ b, b ≠ a → H b = G b)
    (m : ℕ) (hm : m ≤ n)
    (hc : t + ∑ b, (initialSegment n m \ H b).card ≤ m) :
    ∃ l ≤ n, t + ∑ b, (initialSegment n l \ G b).card ≤ l := by
  have cost :
      (∑ b, (initialSegment n m \ G b).card) ≤
      (∑ b, (initialSegment n m \ H b).card) + (if m = j.val then 1 else 0) := by
    rw [← sum_erase_add univ (fun b => (initialSegment n m \ G b).card) (mem_univ a),
      ← sum_erase_add univ (fun b => (initialSegment n m \ H b).card) (mem_univ a)]
    have heq : (∑ b ∈ univ.erase a, (initialSegment n m \ G b).card) =
        ∑ b ∈ univ.erase a, (initialSegment n m \ H b).card := by
      refine sum_congr rfl (fun b hb => ?_)
      rw [hne b (mem_erase.mp hb).1]
    rw [heq, ha, add_assoc]
    exact Nat.add_le_add_left (transport_cost (hj a) step m) _
  by_cases e : m = j.val
  · subst m
    refine ⟨j.val+1, j.isLt, ?_⟩
    have eq : (∑ b, (initialSegment n (j.val+1) \ G b).card) =
        ∑ b, (initialSegment n j.val \ G b).card :=
      sum_congr rfl fun b _ => congrArg Finset.card (cost_extend _ _ (hj b))
    rw [eq]
    simp only [if_true] at cost
    omega
  · rw [if_neg e] at cost
    exact ⟨m,hm,by omega⟩

/-- Lower one entry of a tuple just before a common coordinate. Any
certificate for the lowered tuple lifts, possibly one position later. -/
theorem witness {n r t : ℕ} {F : Finset (Finset (Fin n))}
    (inter : IsRWiseTIntersecting n r t F)
    (shift : ∀ A ∈ F, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → insert i (A.erase j) ∈ F)
    (G : Fin r → Finset (Fin n)) (hg : ∀ b, G b ∈ F) :
    ∃ l ≤ n, t + ∑ b, (initialSegment n l \ G b).card ≤ l := by
  classical
  suffices aux : ∀ w : ℕ, ∀ G : Fin r → Finset (Fin n), (∀ b, G b ∈ F) →
      (∑ b, ∑ x ∈ G b, x.val) = w →
      ∃ l ≤ n, t + ∑ b, (initialSegment n l \ G b).card ≤ l from aux _ G hg rfl
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro A hA hw
    let C := univ.filter (fun x : Fin n => ∀ b, x ∈ A b)
    have ht : t ≤ C.card := inter A hA
    by_cases mono : ∀ i j : Fin n, i.val + 1 = j.val → j ∈ C → i ∈ C
    · have hsub : ∀ b, initialSegment n t ⊆ A b := by
        intro b x hx
        have hxt : x.val < t := (mem_filter.mp hx).2
        have hxC : x ∈ C := by
          by_contra hn
          have hs : C ⊆ Iio x := by
            intro y hy
            exact mem_Iio.mpr (lt_of_not_ge fun h => hn (downward C mono h hy))
          have := card_le_card hs
          rw [Fin.card_Iio] at this
          omega
        exact (mem_filter.mp hxC).2 b
      have hc : C.card ≤ n := by simpa using card_le_univ C
      refine ⟨t,ht.trans hc,?_⟩
      have hz : ∀ b, initialSegment n t \ A b = ∅ :=
        fun b => sdiff_eq_empty_iff_subset.mpr (hsub b)
      simp [hz]
    · push Not at mono
      obtain ⟨i,j,hij,hj,hi⟩ := mono
      have allj : ∀ b, j ∈ A b := (mem_filter.mp hj).2
      obtain ⟨a,hia⟩ : ∃ a, i ∉ A a :=
        not_forall.mp (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
      let B := Function.update A a (insert i ((A a).erase j))
      have ha : B a = insert i ((A a).erase j) := Function.update_self ..
      have he : ∀ b, b ≠ a → B b = A b := fun b hb => Function.update_of_ne hb ..
      have hB (b) : B b ∈ F := by
        by_cases e : b = a
        · subst b
          rw [ha]
          exact shift _ (hA a) i j (by omega) hia (allj a)
        · rw [he b e]
          exact hA b
      have drop : (∑ b, ∑ x ∈ B b, x.val) < w := by
        rw [← hw]
        apply sum_lt_sum
        · intro b _
          by_cases e : b = a
          · subst b
            rw [ha]
            exact (weight_drop hia (allj a) hij).le
          · rw [he b e]
        · refine ⟨a,mem_univ _,?_⟩
          rw [ha]
          exact weight_drop hia (allj a) hij
      obtain ⟨m,hm,hc⟩ := ih _ drop B hB rfl
      exact lower_tuple hij allj ha he m hm hc

end PrefixWitness

namespace PrefixWitness

/-- A prefix certificate is sufficient even without any compression. -/
theorem sufficient {n r t : ℕ} {F : Finset (Finset (Fin n))}
    (h : ∀ G : Fin r → Finset (Fin n), (∀ b, G b ∈ F) →
      ∃ l ≤ n, t + ∑ b, (initialSegment n l \ G b).card ≤ l) :
    IsRWiseTIntersecting n r t F := by
  classical
  intro G hG
  obtain ⟨l,hl,hs⟩ := h G hG
  let P := initialSegment n l
  let C := univ.filter (fun x : Fin n => ∀ b, x ∈ G b)
  let U := univ.biUnion (fun b => P \ G b)
  have hP : P.card = l := by
    rcases hl.eq_or_lt with e|e
    · subst l
      have : P = univ := by
        ext x
        exact iff_of_true (mem_filter.mpr ⟨mem_univ _,x.isLt⟩) (mem_univ _)
      rw [this]
      simp
    · have : P = Iio (⟨l,e⟩ : Fin n) := by
        ext x
        simp only [P, initialSegment, mem_filter, mem_univ, true_and, mem_Iio]
        rfl
      rw [this,Fin.card_Iio]
  have hsub : P ⊆ C ∪ U := by
    intro x hx
    by_cases hall : ∀ b, x ∈ G b
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hall⟩)
    obtain ⟨b,hb⟩ := not_forall.mp hall
    exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_univ _,mem_sdiff.mpr ⟨hx,hb⟩⟩)
  have hU : U.card ≤ ∑ b, (P \ G b).card := card_biUnion_le
  have hcard := (card_le_card hsub).trans (card_union_le C U)
  change t + ∑ b, (P \ G b).card ≤ l at hs
  change t ≤ C.card
  omega

end PrefixWitness

theorem diagonal {n r t k : ℕ} (hr : 3 ≤ r)
    {A : Finset (Fin n)} (hk : A ∈ powersetCard k (univ : Finset (Fin n)))
    (h : ∃ l ≤ n, t + ∑ _b : Fin r, (initialSegment n l \ A).card ≤ l) :
    ∃ i ≤ min (k-t) ((n-t)/r), A ∈ H n k i (initialSegment n (t+r*i)) := by
  obtain ⟨l,hl,hs⟩ := h
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
  let P := initialSegment n l
  let d := (P \ A).card
  have hP : P.card = l := by
    rcases hl.eq_or_lt with e|e
    · subst l
      have : P = univ := by
        ext x
        exact iff_of_true (mem_filter.mpr ⟨mem_univ _,x.isLt⟩) (mem_univ _)
      rw [this]
      simp
    · have : P = Iio (⟨l,e⟩ : Fin n) := by
        ext x
        simp only [P, initialSegment, mem_filter, mem_univ, true_and, mem_Iio]
        rfl
      rw [this,Fin.card_Iio]
  change t + r*d ≤ l at hs
  have sub : P ⊆ A ∪ (P \ A) := by
    intro x hx
    by_cases ha : x ∈ A
    · exact mem_union_left _ ha
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,ha⟩)
  have hcard : l ≤ k + d := by
    have hle := (card_le_card sub).trans (card_union_le A (P \ A))
    rw [hP,(mem_powersetCard.mp hk).2] at hle
    exact hle
  have hd : 2*d ≤ r*d := Nat.mul_le_mul_right _ (by omega)
  refine ⟨d, le_min (by omega) ?_, mem_filter.mpr ⟨hk,?_⟩⟩
  · exact (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by rw [mul_comm]; omega)
  · apply card_le_card
    intro x hx
    obtain ⟨hp,ha⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hp).2 hs⟩,ha⟩

/-- Compression plus the simultaneous prefix test. -/
def H1 : Prop :=
  ∀ n k r t : ℕ, ∀ F : Finset (Finset (Fin n)),
    F ⊆ powersetCard k (univ : Finset (Fin n)) →
    IsRWiseTIntersecting n r t F →
    ∃ C : Finset (Finset (Fin n)), C.card = F.card ∧
      C ⊆ powersetCard k (univ : Finset (Fin n)) ∧
      (∀ A ∈ C, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → insert i (A.erase j) ∈ C) ∧
      ∀ G : Fin r → Finset (Fin n), (∀ b, G b ∈ C) →
        ∃ l ≤ n, t + ∑ b, (initialSegment n l \ G b).card ≤ l

/-- Remaining numerical bound for a shifted subfamily of the union of the candidates.
For every tuple the total number of holes in a common prefix must fit its budget. -/
def H2 : Prop :=
  ∀ r t k n : ℕ, 3 ≤ r → 1 ≤ t → t ≤ k → r * k ≤ (r-1)*n →
    ∀ C : Finset (Finset (Fin n)),
      (∀ A ∈ C, ∃ i ≤ min (k-t) ((n-t)/r), A ∈ H n k i (initialSegment n (t+r*i))) →
      (∀ A ∈ C, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → insert i (A.erase j) ∈ C) →
      (∀ G : Fin r → Finset (Fin n), (∀ b, G b ∈ C) →
        ∃ l ≤ n, t + ∑ b, (initialSegment n l \ G b).card ≤ l) →
      C.card ≤ (range (min (k-t) ((n-t)/r) + 1)).sup
        (fun i => (H n k i (initialSegment n (t+r*i))).card)

theorem normalize : H1 := by
  intro n k r t F hk ht
  obtain ⟨C, hc, hu, hi, hs⟩ := compress_uniform F hk ht
  exact ⟨C,hc,hu,hs,PrefixWitness.witness hi hs⟩

theorem main : H1 → H2 → type_of% @OMA.S_uniform_rwise_t_intersection_extremal.main := by
  intro norm estimate r t k n hr ht htk hn F hk hi
  obtain ⟨C, hc, hu, hs, hp⟩ := norm n k r t F hk hi
  rw [← hc]
  exact estimate r t k n hr ht htk hn C
    (fun A hA => diagonal hr (hu hA) (hp (fun _ => A) (fun _ => hA))) hs hp

theorem criterion_iff : H2 ↔ (type_of% @OMA.S_uniform_rwise_t_intersection_extremal.main) := by
  refine ⟨main normalize, ?_⟩
  intro h r t k n hr ht htk hn C hm _ hp
  refine h r t k n hr ht htk hn C ?_ (PrefixWitness.sufficient hp)
  intro A hA
  obtain ⟨i,_,h⟩ := hm A hA
  exact (mem_filter.mp h).1

end OMA.R_uniform_rwise_t_intersection_extremal_R1

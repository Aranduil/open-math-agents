import OMAReductions.R_arxiv_2511_18952_R3

/-!
# Splitting a vertex in the singleton critical case

Based on Cameron-Lyons's R3, Harry-Jing's splitting proposal (desk #3105328)
and the tight-set switch of d8 (#3204238). Outgoing pairs are handled by
prescribed root sets, so no lower bound on in-capable links is needed.

Put q = k+1. We settle the case of two extra roots and a vertex v of
degree m at most 2k. This includes all orders n ≤ 2k+3 with two roots.
We can isolate ANY such v, even if the links there are all directed out.

The smaller rows allow us to cap indegrees at q and at k on v.
They also give strict q-sparsity on every nonsingleton vertex set.
Take m-k outgoing links at v and match them to the other k incidences,
one per slot. The slot may be empty. For every nonempty X off v,
require the number of pairs within X to be at most q(|X|-1)-i(X).
The proof in match_slots switches one pair outside a maximal tight set
when every vacant slot is blocked.

Delete v, keeping it formally as a root in every color. For a slot
whose first link enters v add a marked arc from its tail to its mate's
head, if matched. For a slot whose first link leaves v use a special
color rooted at the other ends of the links in that slot. The two
possibilities have the same cut cost up to the respective head and
root contributions. The ordinary colors take one root each off v,
with multiplicities given by the original indegree deficits there.
The slot bound gives the hypotheses of grow_all. Each slot accounts
for at most one special color or one marked arc, so some ordinary
color uses only original links. Keep this color as F.

We do not need to lift individual trees. By save_color the remaining
links are k-sparse off v even when charging the pairs. Adding v costs
at most k more because each slot contributes at most one end beyond
its charged pair. The original complement also has indegrees at most
k, including at the root of F because it was a genuine deficit.

Finally supply_seed works for any number c of roots. Since one root
is isolated, c-1 rooted trees must cover all n-c links. Truncate one
to d links and sum cut bounds to get precisely the seed test of R3.
-/

namespace OMA.R_arxiv_2511_18952_R3_H1_R1
open OMA.S_arxiv_2511_18952 OMA.R_arxiv_2511_18952_R3 Finset
open scoped Classical

variable {n k d e a : ℕ} {ι β : Type} [Fintype ι]

lemma delta_sum (i : ι) (u v : ι → ℤ) (h : ∀ j, j ≠ i → u j = v j) :
    (∑ j, u j) + v i = (∑ j, v j) + u i := by
  rw [← add_sum_erase _ u (mem_univ i), ← add_sum_erase _ v (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, u j = ∑ j ∈ univ.erase i, v j :=
    sum_congr rfl fun j hj => h j (mem_erase.mp hj).1
  rw [he]
  ring

lemma two_delta (i j : ι) (hne : i ≠ j) (u v : ι → ℤ)
    (h : ∀ t, t ≠ i → t ≠ j → u t = v t) :
    (∑ t, u t) + v i + v j = (∑ t, v t) + u i + u j := by
  have h₁ := delta_sum i u (Function.update u i (v i)) fun x hx => by simp [hx]
  have h₂ := delta_sum j (Function.update u i (v i)) v (by
    intro x hx
    by_cases he : x = i
    · simp [he]
    simp [he,h x he hx])
  simp only [Function.update_self, Function.update_of_ne hne.symm] at h₁ h₂
  omega

lemma inside_super (x y : Fin n) (X Y : Finset (Fin n)) :
    (if x ∈ X ∧ y ∈ X then (1:ℤ) else 0) + (if x ∈ Y ∧ y ∈ Y then 1 else 0) ≤
    (if x ∈ X ∪ Y ∧ y ∈ X ∪ Y then 1 else 0) +
    (if x ∈ X ∩ Y ∧ y ∈ X ∩ Y then 1 else 0) := by
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;>
    by_cases hu : x ∈ Y <;> by_cases hw : y ∈ Y <;> simp [hx,hy,hu,hw]

/- The right ends f are the k slots. A slot's second entry is v when
   vacant. Only multiplicities of the second entries need be preserved. -/
set_option maxHeartbeats 3000000 in
lemma match_slots (v : Fin n) (f : ι → Fin n) (A : Finset (Fin n) → ℤ)
    (ha : ∀ X, v ∉ X → X.Nonempty → 0 ≤ A X)
    (hs : ∀ X Y, v ∉ X → v ∉ Y → (X ∩ Y).Nonempty →
      A (X ∪ Y) + A (X ∩ Y) ≤ A X + A Y)
    (L : Finset β) (p : β → Fin n) (hp : ∀ l ∈ L, p l ≠ v)
    (hl : L.card ≤ Fintype.card ι)
    (hc : ∀ X, v ∉ X → X.Nonempty →
      (∑ i, if f i ∈ X then (1:ℤ) else 0) +
      (∑ l ∈ L, if p l ∈ X then (1:ℤ) else 0) ≤ Fintype.card ι + A X) :
    ∃ g : ι → Fin n, ∀ X : Finset (Fin n), v ∉ X →
      (∑ i, if g i ∈ X then (1:ℤ) else 0) =
        (∑ l ∈ L, if p l ∈ X then (1:ℤ) else 0) ∧
      (X.Nonempty → (∑ i, if f i ∈ X ∧ g i ∈ X then (1:ℤ) else 0) ≤ A X) := by
  induction L using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => v, fun X hv => ?_⟩
    simp [hv]
    exact ha X hv
  | @insert l L h ih =>
    rw [card_insert_of_notMem h] at hl
    simp only [sum_insert h] at hc
    obtain ⟨g,hg⟩ := ih (fun t ht => hp t (mem_insert_of_mem ht)) (by omega)
      (fun X hv hx => by have := hc X hv hx; split at this <;> omega)
    have hpl := hp l (mem_insert_self _ _)
    let I (X : Finset (Fin n)) := ∑ i, if f i ∈ X ∧ g i ∈ X then (1:ℤ) else 0
    let T := univ.filter fun X : Finset (Fin n) => v ∉ X ∧ p l ∈ X ∧ I X = A X
    have hvac : ∃ i, g i = v := by
      by_contra! hn
      have he := (hg (univ.erase v) (by simp)).1
      rw [sum_boole, sum_boole] at he
      have hall : (univ.filter fun i => g i ∈ univ.erase v) = univ := by ext; simp [hn]
      rw [hall,card_univ] at he
      have hb := card_filter_le L (fun t => p t ∈ univ.erase v)
      omega
    by_cases hadd : ∃ i, g i = v ∧ ∀ X ∈ T, f i ∉ X
    · obtain ⟨i,hi,hi'⟩ := hadd
      let g' := Function.update g i (p l)
      refine ⟨g', fun X hv => ?_⟩
      rw [sum_insert h, ← (hg X hv).1]
      constructor
      · have he := delta_sum i (fun j => if g' j ∈ X then (1:ℤ) else 0)
          (fun j => if g j ∈ X then (1:ℤ) else 0) (by intro j hj; simp [g',hj])
        simp only [g',Function.update_self,hi,if_neg hv] at he
        unfold g'
        omega
      intro hx
      have he := delta_sum i (fun j => if f j ∈ X ∧ g' j ∈ X then (1:ℤ) else 0)
        (fun j => if f j ∈ X ∧ g j ∈ X then (1:ℤ) else 0) (by intro j hj; simp [g',hj])
      have hh : I X ≤ A X := (hg X hv).2 hx
      have hn : f i ∈ X → p l ∈ X → I X ≠ A X :=
        fun hf hpx ht => hi' X (mem_filter.mpr ⟨mem_univ _,hv,hpx,ht⟩) hf
      simp only [g',Function.update_self,hi,hv,and_false,if_false] at he
      unfold g'
      unfold I at *
      split at he
      · next h => have := hn h.1 h.2; omega
      omega
    push Not at hadd
    obtain ⟨i,hi⟩ := hvac
    obtain ⟨Y,hY,_⟩ := hadd i hi
    obtain ⟨B,hB,hmax⟩ := T.exists_max_image card ⟨Y,hY⟩
    obtain ⟨_,hvB,hlB,htB⟩ := mem_filter.mp hB
    have sub : ∀ X ∈ T, X ⊆ B := by
      intro X hx
      obtain ⟨_,hvX,hlX,htX⟩ := mem_filter.mp hx
      have hne : (X ∩ B).Nonempty := ⟨p l,by simp [hlX,hlB]⟩
      have hvu : v ∉ X ∪ B := by simp [hvX,hvB]
      have h₁ : I (X ∪ B) ≤ A (X ∪ B) := (hg _ hvu).2 ⟨p l,mem_union_left _ hlX⟩
      have h₂ : I (X ∩ B) ≤ A (X ∩ B) := (hg _ (by simp [hvX])).2 hne
      have h₃ : I X + I B ≤ I (X ∪ B) + I (X ∩ B) := by
        unfold I
        rw [← sum_add_distrib,← sum_add_distrib]
        exact sum_le_sum fun j _ => inside_super _ _ _ _
      have h₄ := hs X B hvX hvB hne
      have hu := hmax (X ∪ B) (mem_filter.mpr
        ⟨mem_univ _,hvu,mem_union_left _ hlX,by omega⟩)
      exact (union_subset_iff.mp (le_of_eq
        (eq_of_subset_of_card_le subset_union_right hu).symm)).1
    have hall (j) (hj : g j = v) : f j ∈ B := by
      obtain ⟨X,hx,hjx⟩ := hadd j hj
      exact sub X hx hjx
    have hout : ∃ j, f j ∉ B ∧ g j ∉ B := by
      by_contra! he
      have hb := hc B hvB ⟨_,hlB⟩
      rw [if_pos hlB, ← (hg B hvB).1, ← htB] at hb
      have heq : (∑ t, if f t ∈ B then (1:ℤ) else 0) +
          (∑ t, if g t ∈ B then (1:ℤ) else 0) = Fintype.card ι + I B := by
        unfold I
        rw [← sum_add_distrib,show (Fintype.card ι:ℤ) = ∑ _t : ι, (1:ℤ) by simp]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun t _ => ?_
        by_cases h : f t ∈ B
        · simp [h]
        simp [h,he t h]
      omega
    obtain ⟨j,hfj,hgj⟩ := hout
    have hfi := hall i hi
    have hij : i ≠ j := by rintro rfl; contradiction
    let g' := Function.update (Function.update g i (g j)) j (p l)
    refine ⟨g',fun X hv => ?_⟩
    rw [sum_insert h, ← (hg X hv).1]
    constructor
    · have he := two_delta i j hij (fun t => if g' t ∈ X then (1:ℤ) else 0)
        (fun t => if g t ∈ X then (1:ℤ) else 0) (by intro t ht ht'; simp [g',ht,ht'])
      simp only [g',Function.update_of_ne hij, Function.update_self,hi,if_neg hv] at he
      unfold g'
      omega
    intro hx
    have he := two_delta i j hij (fun t => if f t ∈ X ∧ g' t ∈ X then (1:ℤ) else 0)
      (fun t => if f t ∈ X ∧ g t ∈ X then (1:ℤ) else 0) (by intro t ht ht'; simp [g',ht,ht'])
    have hh : I X ≤ A X := (hg X hv).2 hx
    have hnew : f j ∈ X → p l ∈ X → I X ≠ A X :=
      fun hf hx' ht => hfj (sub X (mem_filter.mpr ⟨mem_univ _,hv,hx',ht⟩) hf)
    have hold : f i ∈ X → g j ∈ X → I X ≠ A X := by
      intro hf hgj' ht
      have hne : (X ∩ B).Nonempty := ⟨_,mem_inter.mpr ⟨hf,hfi⟩⟩
      have hvu : v ∉ X ∪ B := by simp [hv,hvB]
      have h₁ : I (X ∪ B) ≤ A (X ∪ B) := (hg _ hvu).2 ⟨p l,mem_union_right _ hlB⟩
      have h₂ : I (X ∩ B) ≤ A (X ∩ B) := (hg _ (by simp [hv])).2 hne
      have h₃ : I X + I B ≤ I (X ∪ B) + I (X ∩ B) := by
        unfold I
        rw [← sum_add_distrib,← sum_add_distrib]
        exact sum_le_sum fun t _ => inside_super _ _ _ _
      have h₄ := hs X B hv hvB hne
      exact hgj (sub (X ∪ B) (mem_filter.mpr
        ⟨mem_univ _,hvu,mem_union_right _ hlB,by omega⟩) (mem_union_left _ hgj'))
    simp only [g',Function.update_of_ne hij,Function.update_self,hi,hv,and_false,if_false] at he
    unfold g'
    unfold I at *
    by_cases h₁ : f i ∈ X ∧ g j ∈ X
    · have := hold h₁.1 h₁.2
      rw [if_pos h₁] at he
      by_cases h₂ : f j ∈ X ∧ p l ∈ X
      · rw [if_pos h₂,if_pos (And.intro h₂.1 h₁.2)] at he
        omega
      rw [if_neg h₂] at he
      split at he <;> omega
    rw [if_neg h₁] at he
    by_cases h₂ : f j ∈ X ∧ p l ∈ X
    · have := hnew h₂.1 h₂.2
      rw [if_pos h₂] at he
      split at he <;> omega
    rw [if_neg h₂] at he
    split at he <;> omega

lemma cut_account (E : β → Fin n × Fin n) (D : Finset β) (X : Finset (Fin n)) :
    (∑ l ∈ D, if (E l).1 ∉ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) +
    (∑ l ∈ D, if (E l).1 ∈ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) =
    ∑ l ∈ D, if (E l).2 ∈ X then (1:ℤ) else 0 := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : (E l).1 ∈ X <;> simp [h]

lemma head_sum (E : β → Fin n × Fin n) (D : Finset β) (X : Finset (Fin n)) :
    (∑ x ∈ X, ((D.filter fun l => (E l).2 = x).card : ℤ)) =
    ∑ l ∈ D, if (E l).2 ∈ X then (1:ℤ) else 0 := by
  have hh (x : Fin n) : ((D.filter fun l => (E l).2 = x).card : ℤ) =
      ∑ l ∈ D, if (E l).2 = x then (1:ℤ) else 0 := by rw [sum_boole]
  simp only [hh]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => by simp

lemma sing_row (V : Finset (Fin n)) :
    subpartition (V.image fun x => {x}) ∧ (V.image fun x => ({x} : Finset (Fin n))).card = V.card := by
  refine ⟨⟨?_,?_⟩,card_image_of_injective _ (by simp [Function.Injective])⟩
  · simp
  rintro _ hx _ hy hne
  obtain ⟨x,_,rfl⟩ := mem_image.mp hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hy
  simpa using hne

lemma full_row (P : Finset (Finset (Fin n))) (hp : subpartition P) (hc : P.card = n) :
    P = univ.image fun x => {x} := by
  have hsum : ∑ S ∈ P, S.card ≤ n := by
    rw [← card_biUnion (s := P) (t := fun x => x) (fun X hx Y hy hne => hp.2 X hx Y hy hne)]
    simpa using card_le_univ (P.biUnion (fun x => x))
  apply eq_of_subset_of_card_le _ (by rw [(sing_row _).2, hc];simp)
  intro S hs
  have hlow : ∑ _T ∈ P.erase S, (1:ℕ) ≤ ∑ T ∈ P.erase S, T.card :=
    sum_le_sum fun T ht => card_pos.mpr (hp.1 T (mem_of_mem_erase ht))
  rw [← add_sum_erase _ _ hs] at hsum
  simp at hlow
  have := card_erase_add_one hs
  have := card_pos.mpr (hp.1 S hs)
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  exact mem_image_of_mem _ (mem_univ x)

lemma singleton_in (G : MixedGraph n e a) (z : Fin e → Bool) (V : Finset (Fin n)) :
    (∑ S ∈ V.image (fun x => ({x} : Finset (Fin n))), ∑ l,
      if (direction G z l).1 ∉ S ∧ (direction G z l).2 ∈ S then (1:ℤ) else 0) =
      ∑ l, if (direction G z l).2 ∈ V then (1:ℤ) else 0 := by
  rw [sum_image (by simp [Set.InjOn]), ← head_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_boole]
  congr 2
  apply filter_congr
  intro l _
  have hn : (direction G z l).1 ≠ (direction G z l).2 := by
    cases l with
    | inr i => exact G.loopless _
    | inl i =>
      cases hz : z i
      · simpa [direction,hz] using G.loopless (.inl i)
      simpa [direction,hz] using (G.loopless (.inl i)).symm
  simp only [mem_singleton]
  exact ⟨And.right,fun h => ⟨fun he => hn (he.trans h.symm),h⟩⟩

lemma total_links (G : MixedGraph n e a) (P : Finset (Finset (Fin n)))
    (hp : subpartition P) (hc : P.card = n) : crossing G P = e + a := by
  rw [full_row P hp hc]
  have h := plain_count G.ends (crossing G) (direction G) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => false) (fun _ => 1)
    _ (sing_row univ).1 (by simp)
  rw [singleton_in] at h
  simp at h
  omega

set_option maxHeartbeats 1000000 in
lemma sparse_row (G : MixedGraph n e a) (z : Fin e → Bool)
    (hm : ∀ Q, subpartition Q → Q.card < n →
      (k:ℤ)*(Q.card-1:ℤ) + Q.card ≤ (crossing G Q : ℤ) + 1)
    (ht : (e:ℤ)+a = (k+1:ℤ)*(n-1) - 1) (X : Finset (Fin n)) (hx : X.Nonempty) :
    (∑ l, if (direction G z l).1 ∈ X ∧ (direction G z l).2 ∈ X then (1:ℤ) else 0) ≤
      (k+1:ℤ)*(X.card-1) - (if X.card = 1 then 0 else 1) := by
  let V := univ \ X
  let Q := V.image (fun x => ({x} : Finset (Fin n)))
  obtain ⟨hq,hcard⟩ := sing_row V
  have hv : V.card + X.card = n := by
    simpa [V] using card_sdiff_add_card_eq_card (subset_univ X)
  have hnot : X ∉ Q := by
    intro h
    obtain ⟨x,hx',he⟩ := mem_image.mp h
    exact (mem_sdiff.mp hx').2 (he ▸ mem_singleton_self x)
  have hp : subpartition (insert X Q) := by
    refine ⟨by simpa only [forall_mem_insert] using And.intro hx hq.1,?_⟩
    have hdis : ∀ S ∈ Q, Disjoint X S := by
      intro S hs
      obtain ⟨x,hy,rfl⟩ := mem_image.mp hs
      simpa using (mem_sdiff.mp hy).2
    intro S hs T ht' hne
    rcases mem_insert.mp hs with rfl|hs <;> rcases mem_insert.mp ht' with rfl|ht'
    · contradiction
    · exact hdis _ ht'
    · exact (hdis _ hs).symm
    · exact hq.2 S hs T ht' hne
  have h := plain_count G.ends (crossing G) (direction G) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) z (fun _ => 1) _ hp (by
      intro x
      by_cases hh : x ∈ X <;> simp [Q,V,hh])
  rw [sum_insert hnot,singleton_in] at h
  have H := cut_account (direction G z) univ X
  have hc : (∑ l, if (direction G z l).2 ∈ V then (1:ℤ) else 0) +
      (∑ l, if (direction G z l).2 ∈ X then (1:ℤ) else 0) = (e:ℤ)+a := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _l : Sum (Fin e) (Fin a), (1:ℤ) := sum_congr rfl fun l _ => by
        by_cases hh : (direction G z l).2 ∈ X <;> simp [V,hh]
      _ = _ := by simp
  have hq' : (insert X Q).card = V.card + 1 := by rw [card_insert_of_notMem hnot];exact congrArg (·+1) hcard
  simp only [ne_eq,one_ne_zero,not_false_eq_true,and_false,if_false,sum_const_zero,add_zero] at h
  have hh := card_pos.mpr hx
  split
  next h1 =>
    have h2 := total_links G _ hp (by omega)
    rw [h2,Nat.cast_add] at h
    rw [h1]
    simp only [Nat.cast_one,sub_self,mul_zero]
    linarith
  next h1 =>
    have he := hm _ hp (by omega)
    have hsize : ((insert X Q).card:ℤ) = n+1-(X.card:ℤ) := by omega
    rw [hsize] at he
    linarith

set_option maxHeartbeats 2000000 in
lemma choose_heads (G : MixedGraph n e a) (v : Fin n)
    (hm : ∀ Q, subpartition Q → Q.card < n →
      (k:ℤ)*(Q.card-1:ℤ) + Q.card ≤ (crossing G Q : ℤ) + 1)
    (ht : (e:ℤ)+a = (k+1:ℤ)*(n-1) - 1) :
    ∃ z, ∀ x, (univ.filter fun l => (direction G z l).2 = x).card +
      (if v = x then 1 else 0) ≤ k+1 := by
  let L (i : Fin e) (b : Bool) (X : Finset (Fin n)) : ℤ :=
    let xy := if b then (G.ends (.inl i)).swap else G.ends (.inl i)
    if xy.1 ∉ X ∧ xy.2 ∈ X then 1 else 0
  let r (X : Finset (Fin n)) :=
    (∑ i : Fin e, if (G.ends (.inl i)).1 ∈ X ∧ (G.ends (.inl i)).2 ∈ X then (1:ℤ) else 0) +
    (∑ i : Fin a, if (G.ends (.inr i)).2 ∈ X then (1:ℤ) else 0) +
    (if v ∈ X then 1 else 0) - (k+1:ℤ)*X.card
  have eqn (z : Fin e → Bool) (X : Finset (Fin n)) :
      r X + ∑ i, L i (z i) X =
      (∑ l, if (direction G z l).2 ∈ X then (1:ℤ) else 0) +
        (if v ∈ X then 1 else 0) - (k+1:ℤ)*X.card := by
    rw [Fintype.sum_sum_type]
    have he : (∑ i : Fin e, if (G.ends (.inl i)).1 ∈ X ∧ (G.ends (.inl i)).2 ∈ X then (1:ℤ) else 0) +
        (∑ i, L i (z i) X) = ∑ i : Fin e, if (direction G z (.inl i)).2 ∈ X then (1:ℤ) else 0 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hx : (G.ends (.inl i)).1 ∈ X <;>
        by_cases hy : (G.ends (.inl i)).2 ∈ X <;> cases hh : z i <;>
        simp [direction,L,hh,hx,hy]
    unfold r
    rw [← he]
    have help (u w x y t : ℤ) : u + w + x - y + t = u + t + w + x - y := by ring
    exact help _ _ _ _ _
  have hr (X : Finset (Fin n)) (_ : True) : r X ≤ 0 := by
    by_cases hX : X.Nonempty
    · let V := univ \ X
      have hv : V.card + X.card = n := by simpa [V] using card_sdiff_add_card_eq_card (subset_univ X)
      obtain ⟨hp,hc⟩ := sing_row V
      have he := hm _ hp (by have := card_pos.mpr hX; omega)
      rw [hc] at he
      let z : Fin e → Bool := fun _ => false
      let u (x) : Fin 3 := if x ∈ X then 0 else 1
      have H := plain_count G.ends (crossing G) (direction G) (fun _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl) z u _ hp (by
          intro x
          by_cases hh : x ∈ X <;> simp [V,u,hh])
      rw [singleton_in] at H
      have ha : (∑ i : Fin e, if u (direction G z (.inl i)).1 ≠ 0 ∧
          u (direction G z (.inl i)).2 = 0 then (1:ℤ) else 0) = ∑ i, L i (z i) X := by
        refine sum_congr rfl fun i _ => ?_
        simp [u,L,direction,z]
      rw [ha] at H
      have hh : (∑ l, if (direction G z l).2 ∈ V then (1:ℤ) else 0) +
          (∑ l, if (direction G z l).2 ∈ X then (1:ℤ) else 0) = (e:ℤ)+a := by
        rw [← sum_add_distrib]
        calc
          _ = ∑ _l : Sum (Fin e) (Fin a), (1:ℤ) := sum_congr rfl fun l _ => by
            by_cases hh : (direction G z l).2 ∈ X <;> simp [V,hh]
          _ = _ := by simp
      have hsize : (V.card : ℤ) = n - (X.card:ℤ) := by omega
      rw [hsize] at he
      have hr' := eqn z X
      split at hr' <;> linarith only [hr',hh,H,ht,he]
    simp [r,not_nonempty_iff_eq_empty.mp hX]
  have hs (i b) (X Y : Finset (Fin n)) :
      L i b (X ⊓ Y) + L i b (X ⊔ Y) ≤ L i b X + L i b Y := by
    let xy := if b then (G.ends (.inl i)).swap else G.ends (.inl i)
    rw [add_comm (L i b (X ⊓ Y))]
    exact cut_bit X Y xy.1 xy.2
  have hop (i) (X Y : Finset (Fin n)) (h : 0 < L i false X) (h' : 0 < L i true Y) :
      L i false (X ⊓ Y) = 0 ∧ L i false (X ⊔ Y) = 0 := by
    simp [L] at h h'
    split at h <;> try omega
    split at h' <;> try omega
    rename_i hh hh'
    simp [L,hh.1,hh.2,hh'.1,hh'.2]
  obtain ⟨z,hz⟩ := orientation_choice univ (fun _ => True) (by simp) L hs
    (by intro i b X; unfold L; dsimp only; split <;> omega) hop r hr (by
      intro z X Y
      simp only [eqn,inf_eq_inter,sup_eq_union]
      have hs : (∑ l, if (direction G z l).2 ∈ X then (1:ℤ) else 0) +
          (∑ l, if (direction G z l).2 ∈ Y then (1:ℤ) else 0) =
          (∑ l, if (direction G z l).2 ∈ X ∩ Y then (1:ℤ) else 0) +
          (∑ l, if (direction G z l).2 ∈ X ∪ Y then (1:ℤ) else 0) := by
        rw [← sum_add_distrib,← sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        by_cases h : (direction G z l).2 ∈ X <;>
          by_cases h' : (direction G z l).2 ∈ Y <;> simp [h,h']
      have hc : ((X ∪ Y).card:ℤ) + (X ∩ Y).card = X.card + (Y.card:ℤ) := by
        exact_mod_cast card_union_add_card_inter X Y
      have hm' := congrArg ((k+1:ℤ) * ·) hc
      simp only [mem_union,mem_inter] at hs ⊢
      by_cases h : v ∈ X <;> by_cases h' : v ∈ Y <;> simp only [h,h',and_self,or_self,and_true,or_true,or_false,and_false,if_false,if_true] <;> linarith only [hs,hm'])
  refine ⟨z,fun x => ?_⟩
  have he := hz {x} trivial
  rw [eqn,sum_boole] at he
  simp only [card_singleton,Nat.cast_one,mul_one,mem_singleton] at he
  by_cases h : v = x <;> simp only [h,if_true,if_false] at he ⊢ <;> omega

lemma head_image (E : β → Fin n × Fin n) (B : Finset β) (R : Finset (Fin n))
    (hc : B.card + R.card = n)
    (hr : ∀ l ∈ B, (E l).2 ∉ R)
    (hi : ∀ l ∈ B, ∀ j ∈ B, (E l).2 = (E j).2 → l = j) :
    B.image (fun l => (E l).2) = univ \ R := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
    exact mem_sdiff.mpr ⟨mem_univ _,hr l hl⟩
  rw [card_image_iff.mpr (show Set.InjOn (fun l => (E l).2) ↑B from
    fun l hl j hj => hi l hl j hj),card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

lemma enter_color (E : β → Fin n × Fin n) (B : Finset β) (R : Finset (Fin n))
    (hc : B.card + R.card = n)
    (hr : ∀ l ∈ B, (E l).2 ∉ R)
    (hi : ∀ l ∈ B, ∀ j ∈ B, (E l).2 = (E j).2 → l = j)
    (h : Fin n → ℕ) (hh : ∀ l ∈ B, h (E l).1 < h (E l).2)
    (X : Finset (Fin n)) (hx : X.Nonempty) :
    (if Disjoint X R then (1:ℤ) else 0) ≤
      ∑ l ∈ B, if (E l).1 ∉ X ∧ (E l).2 ∈ X then (1:ℤ) else 0 := by
  rw [sum_boole]
  split
  next hd =>
    obtain ⟨x,hx',hmin⟩ := exists_min_image X h hx
    have he : x ∈ B.image (fun l => (E l).2) := by
      rw [head_image E B R hc hr hi]
      exact mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hd hx'⟩
    obtain ⟨l,hl,rfl⟩ := mem_image.mp he
    have hne : (B.filter fun l => (E l).1 ∉ X ∧ (E l).2 ∈ X).Nonempty :=
      ⟨l,mem_filter.mpr ⟨hl,fun hy => (hh l hl).not_ge (hmin _ hy),hx'⟩⟩
    exact_mod_cast card_pos.mpr hne
  exact Int.natCast_nonneg _

lemma save_color (E : β → Fin n × Fin n) (A : Finset β) (R : ι → Finset (Fin n))
    (B : ι → Finset β) (ha : ∀ i, B i ⊆ A)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hb : ∀ i, (B i).card + (R i).card = n ∧
      (∀ l ∈ (B i), (E l).2 ∉ (R i)) ∧
      (∀ l ∈ (B i), ∀ j ∈ (B i), (E l).2 = (E j).2 → l = j) ∧
      ∃ h : Fin n → ℕ, ∀ l ∈ (B i), h (E l).1 < h (E l).2)
    (i : ι) (X : Finset (Fin n)) (hx : X.Nonempty) :
    (∑ j, if Disjoint X (R j) then (1:ℤ) else 0) +
      (∑ l ∈ B i, if (E l).1 ∉ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) ≤
    (∑ l ∈ A, if (E l).1 ∉ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) +
      (if Disjoint X (R i) then (1:ℤ) else 0) := by
  let C j := (B j).filter fun l => (E l).1 ∉ X ∧ (E l).2 ∈ X
  have h₁ : (∑ j, (C j).card) ≤ (A.filter fun l => (E l).1 ∉ X ∧ (E l).2 ∈ X).card := by
    have hdis : Set.PairwiseDisjoint (↑(univ : Finset ι)) C :=
      fun p _ q _ hpq => (hd p q hpq).mono (filter_subset _ _) (filter_subset _ _)
    rw [← card_biUnion hdis]
    apply card_le_card
    intro l hl
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hl
    exact filter_subset_filter _ (ha j) hj
  have h₂ : (∑ j ∈ univ.erase i, if Disjoint X (R j) then (1:ℤ) else 0) ≤
      ∑ j ∈ univ.erase i, ((C j).card:ℤ) := by
    refine sum_le_sum fun j _ => ?_
    obtain ⟨hc,hr,hi,h,hh⟩ := hb j
    simpa only [C,sum_boole] using enter_color E _ _ hc hr hi h hh X hx
  rw [← add_sum_erase _ _ (mem_univ i),sum_boole _ (B i),sum_boole _ A]
  rw [← add_sum_erase _ _ (mem_univ i)] at h₁
  rw [← Nat.cast_sum] at h₂
  unfold C at *
  omega

/- One slot can supply a split arc or a root set, never both.
   For an empty slot g i = v and the missing split arc contributes zero. -/
lemma slot_cost (v x y : Fin n) (X : Finset (Fin n)) (hv : v ∉ X) (P : Prop) [Decidable P] :
    (if P then (if Disjoint X ({v,x,y} : Finset (Fin n)) then (1:ℤ) else 0) else 0) -
    (if ¬P ∧ y ≠ v then (if x ∉ X ∧ y ∈ X then 1 else 0) else 0) =
    (if P then 1 else 0) - (if P ∧ x ∈ X then 1 else 0) -
      (if y ∈ X then 1 else 0) + (if x ∈ X ∧ y ∈ X then 1 else 0) := by
  simp only [disjoint_insert_right,disjoint_singleton_right]
  by_cases hp : P <;> by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;>
    simp [hp,hx,hy,hv]
  simp [ne_of_mem_of_not_mem hy hv]

lemma mark_free {κ : Type} [Fintype κ] (B : κ → Finset (β ⊕ ι))
    (M : Finset ι) (hc : M.card < Fintype.card κ)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hs : ∀ i j, Sum.inr j ∈ B i → j ∈ M) :
    ∃ i, ∀ j, Sum.inr j ∉ B i := by
  by_contra! h
  choose f hf using h
  have hin : Function.Injective f := by
    intro i j he
    by_contra hne
    exact disjoint_left.mp (hd i j hne) (hf i) (he.symm ▸ hf j : Sum.inr (f i) ∈ B j)
  have hsub : univ.image f ⊆ M := image_subset_iff.mpr fun i _ => hs i _ (hf i)
  have hle := card_le_card hsub
  rw [card_image_of_injective _ hin,card_univ] at hle
  omega

lemma sum_subtype_int [DecidableEq ι] (M : Finset ι) (f : ι → ℤ) :
    (∑ i : M, f i) = ∑ i, if i ∈ M then f i else 0 := by
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  exact sum_attach M f

/- Partition the root deficits into individual colors. -/
lemma deficits (b : Fin n → ℕ) (v : Fin n) (hv : b v = 0) :
    ∃ w : Fin (∑ x, b x) → Fin n, (∀ i, w i ≠ v) ∧
      ∀ X : Finset (Fin n), (∑ i, if w i ∈ X then (1:ℤ) else 0) =
        ∑ x ∈ X, (b x : ℤ) := by
  let S := Σ x, Fin (b x)
  have hcard : Fintype.card S = ∑ x, b x := by simp [S]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => (e.symm i).1,fun i h => ?_,fun X => ?_⟩
  · have ht := (e.symm i).2.isLt
    change (e.symm i).1 = v at h
    have heq : b (e.symm i).1 = 0 := by rw [h,hv]
    omega
  rw [Equiv.sum_comp e.symm (fun s : S => if s.1 ∈ X then (1:ℤ) else 0)]
  rw [Fintype.sum_sigma]
  have hh : ∀ x : Fin n, (∑ _i : Fin (b x), if x ∈ X then (1:ℤ) else 0) =
      if x ∈ X then (b x:ℤ) else 0 := fun x => by by_cases h : x ∈ X <;> simp [h]
  simp only [hh]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

set_option maxHeartbeats 3000000 in
lemma split_pack [Fintype β] [DecidableEq ι] (hn : 2 ≤ n) (v : Fin n) (E : β → Fin n × Fin n)
    (D : Finset β) (f g : ι → Fin n) (O : Finset ι) (b : Fin n → ℕ)
    (hv : b v = 0) (ht : (∑ x, b x) + O.card = k+1) (hk : Fintype.card ι = k)
    (hb : ∀ X : Finset (Fin n), v ∉ X →
      (∑ x ∈ X, (b x:ℤ)) + (∑ l ∈ D, if (E l).2 ∈ X then (1:ℤ) else 0) +
      (∑ i, if i ∈ O ∧ f i ∈ X then (1:ℤ) else 0) +
      (∑ i, if g i ∈ X then (1:ℤ) else 0) = (k+1:ℤ)*X.card)
    (hs : ∀ X : Finset (Fin n), v ∉ X → X.Nonempty →
      (∑ l ∈ D, if (E l).1 ∈ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) +
      (∑ i, if f i ∈ X ∧ g i ∈ X then (1:ℤ) else 0) ≤ (k+1:ℤ)*(X.card-1)) :
    ∃ (F : Finset β) (r : Fin n) (h : Fin n → ℕ),
      F ⊆ D ∧ r ≠ v ∧ 0 < b r ∧ F.card + 2 = n ∧
      (∀ l ∈ F, (E l).2 ≠ r) ∧
      (∀ l ∈ F, ∀ t ∈ F, (E l).2 = (E t).2 → l = t) ∧
      (∀ l ∈ F, h (E l).1 < h (E l).2) ∧
      ∀ X : Finset (Fin n), v ∉ X → X.Nonempty →
        (∑ l ∈ D, if (E l).1 ∈ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) +
        (∑ i, if f i ∈ X ∧ g i ∈ X then (1:ℤ) else 0) ≤
        (k:ℤ)*(X.card-1) + ∑ l ∈ F, if (E l).1 ∈ X ∧ (E l).2 ∈ X then (1:ℤ) else 0 := by
  obtain ⟨w,hw,hw'⟩ := deficits b v hv
  let J := Fin (∑ x, b x)
  let R : J ⊕ ↥O → Finset (Fin n) := Sum.elim (fun i => {v,w i}) (fun i => {v,f i,g i})
  let M := univ.filter fun i => i ∉ O ∧ g i ≠ v
  let A : Finset (β ⊕ ι) := D.disjSum M
  let L : β ⊕ ι → Fin n × Fin n := Sum.elim E (fun i => (f i,g i))
  have account (X : Finset (Fin n)) (hx : v ∉ X) :
      (∑ i, if Disjoint X (R i) then (1:ℤ) else 0) -
      (∑ l ∈ A, if (L l).1 ∉ X ∧ (L l).2 ∈ X then (1:ℤ) else 0) =
      (∑ l ∈ D, if (E l).1 ∈ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) +
      (∑ i, if f i ∈ X ∧ g i ∈ X then (1:ℤ) else 0) - (k+1:ℤ)*(X.card-1) := by
    have hJ : (∑ i : J, if Disjoint X (R (.inl i)) then (1:ℤ) else 0) =
        (∑ x, b x : ℕ) - (∑ x ∈ X, (b x : ℤ)) := by
      rw [← hw']
      have hi (i : J) : (if Disjoint X (R (.inl i)) then (1:ℤ) else 0) =
          1 - if w i ∈ X then (1:ℤ) else 0 := by
        by_cases hi : w i ∈ X <;> simp [R,hx,hi]
      simp only [hi,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,J,card_univ,Fintype.card_fin]
    have hO := sum_congr (s₁ := univ) rfl fun i _ => slot_cost v (f i) (g i) X hx (i ∈ O)
    simp only [sum_sub_distrib,sum_add_distrib] at hO
    have hct : (∑ i, if i ∈ O then (1:ℤ) else 0) = O.card := by simp
    rw [hct] at hO
    rw [Fintype.sum_sum_type,hJ,show A = D.disjSum M from rfl,sum_disjSum]
    have hl := cut_account E D X
    have hsub := sum_subtype_int O (fun i => if Disjoint X ({v,f i,g i} : Finset (Fin n)) then (1:ℤ) else 0)
    simp only [R,L,Sum.elim_inl,Sum.elim_inr,M,sum_filter] at *
    erw [hsub]
    have hti : ((∑ x, b x : ℕ):ℤ) + O.card = k+1 := by exact_mod_cast ht
    linarith! only [hti,hO,hl,hb X hx]
  have valid (X : Finset (Fin n)) (hx : X.Nonempty) :
      (∑ i, if Disjoint X (R i) then (1:ℤ) else 0) ≤
      (∑ l ∈ A, if (L l).1 ∉ X ∧ (L l).2 ∈ X then (1:ℤ) else 0) := by
    by_cases h : v ∈ X
    · have hh (i) : ¬ Disjoint X (R i) := by
        apply not_disjoint_iff.mpr
        exact ⟨v,h,by cases i <;> simp [R]⟩
      simp [hh]
    have := hs X h hx
    have := account X h
    omega
  obtain ⟨B,hA,hd,hB⟩ := grow_all hn L A R valid
  have hcard : M.card < Fintype.card J := by
    have hsub : M ⊆ univ \ O := fun i hi =>
      mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
    have he := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at he
    have := card_le_univ O
    simp only [J,Fintype.card_fin]
    omega
  obtain ⟨i,hi⟩ := mark_free (fun i => B (.inl i)) M hcard
    (fun i j hij => hd _ _ (by simpa using hij))
    (fun i j hj => inr_mem_disjSum.mp (hA _ hj))
  let F := D.filter fun l => Sum.inl l ∈ B (.inl i)
  have hF : F.image (Sum.inl : β → β ⊕ ι) = B (.inl i) := by
    ext l
    cases l with
    | inl l =>
      have : Sum.inl l ∈ B (.inl i) → l ∈ D := fun hl => inl_mem_disjSum.mp (hA _ hl)
      simp [F]
      exact this
    | inr j => simp [hi]
  have hf (l) (hl : l ∈ F) := (mem_filter.mp hl).2
  have hi' : Function.Injective (Sum.inl : β → β ⊕ ι) := Sum.inl_injective
  obtain ⟨hc,hr,hin,h,hh⟩ := hB (.inl i)
  rw [← hF,card_image_of_injective _ hi'] at hc
  have hsize : F.card + 2 = n := by simpa [R,(hw i).symm] using hc
  have hbpos : 0 < b (w i) := by
    have hx := hw' {w i}
    rw [sum_singleton,sum_boole] at hx
    have hp : 0 < (univ.filter fun j => w j ∈ ({w i} : Finset (Fin n))).card :=
      card_pos.mpr ⟨i,by simp⟩
    omega
  have hroot : ∀ l ∈ F, (E l).2 ≠ w i := by
    intro l hl
    simpa [L,R,show (E l).2 ≠ v from fun he => hr _ (hf l hl) (by simp [L,R,he])]
      using hr _ (hf l hl)
  have hinj : ∀ l ∈ F, ∀ t ∈ F, (E l).2 = (E t).2 → l = t :=
    fun l hl t ht he => hi' (hin _ (hf l hl) _ (hf t ht) he)
  refine ⟨F,w i,h,filter_subset _ _,hw i,hbpos,hsize,hroot,hinj,fun l hl => hh _ (hf l hl),?_⟩
  intro X hx hX
  have hsave := save_color L A R B hA hd hB (.inl i) X hX
  rw [← hF,sum_image hi'.injOn] at hsave
  have h₁ := account X hx
  have h₂ := cut_account E F X
  have h₃ : (∑ l ∈ F, if (E l).2 ∈ X then (1:ℤ) else 0) +
      (if Disjoint X (R (.inl i)) then 0 else 1) = X.card := by
    have hcov := head_image E F {v,w i} (by simpa [(hw i).symm] using hsize)
      (fun l hl => hr _ (hf l hl)) hinj
    rw [← sum_image (f := fun x => if x ∈ X then (1:ℤ) else 0)
      (show Set.InjOn (fun l => (E l).2) ↑F from fun l hl t ht => hinj l hl t ht),hcov,sum_boole]
    have he : ((univ \ {v,w i}).filter fun x => x ∈ X) = X.erase (w i) := by
      ext x
      by_cases h : x ∈ X
      · simp [ne_of_mem_of_not_mem h hx,h]
      simp [h]
    rw [he]
    by_cases hxi : w i ∈ X
    · have := card_pos.mpr (show X.Nonempty from ⟨_,hxi⟩)
      simp [R,hx,hxi]; omega
    simp [R,hx,hxi]
  change _ + (∑ l ∈ F, if (E l).1 ∉ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) ≤ _ at hsave
  split_ifs at h₃ hsave <;> linarith only [h₁,h₂,h₃,hsave]

lemma decompose_links [Fintype β] (v : Fin n) (E : β → Fin n × Fin n)
    (hn : 2 ≤ n) (hl : ∀ l, (E l).1 ≠ (E l).2)
    (ht : (Fintype.card β:ℤ) = (k+1:ℤ)*(n-1)-1)
    (hs : ∀ X : Finset (Fin n), X.Nonempty →
      (∑ l, if (E l).1 ∈ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) ≤
        (k+1:ℤ)*(X.card-1) - (if X.card = 1 then 0 else 1))
    (hv : (univ.filter fun l => (E l).2 = v).card ≤ k)
    (hd : (univ.filter fun l => (E l).1 = v ∨ (E l).2 = v).card ≤ 2*k) :
    ∃ D R L : Finset β, R.card = k ∧ L.card ≤ k ∧
      (∀ l ∈ D, (E l).1 ≠ v ∧ (E l).2 ≠ v) ∧
      (∀ l ∈ R, (E l).1 = v ∨ (E l).2 = v) ∧
      (∀ l ∈ L, (E l).1 = v ∧ (E l).2 ≠ v) ∧
      (∀ u : β → ℤ, (∑ l, u l) = (∑ l ∈ D, u l) + (∑ i : R, u i) + ∑ l ∈ L, u l) := by
  let I := univ.filter fun l => (E l).1 = v ∨ (E l).2 = v
  let D := univ \ I
  have hD : ∀ l ∈ D, (E l).1 ≠ v ∧ (E l).2 ≠ v := by simp [D,I]
  have he : D.card + I.card = Fintype.card β := by
    rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  have hI : k ≤ I.card := by
    let U := univ.erase v
    have hc : U.card + 1 = n := by simpa only [card_univ,Fintype.card_fin] using card_erase_add_one (mem_univ v)
    have hx := hs U (card_pos.mp (by omega))
    rw [sum_boole,show (univ.filter fun l => (E l).1 ∈ U ∧ (E l).2 ∈ U) = D by
      ext; simp [D,I,U]] at hx
    have hci : (U.card:ℤ) = n-1 := by omega
    rw [hci] at hx
    have he' : (D.card:ℤ)+I.card = Fintype.card β := by exact_mod_cast he
    split at hx <;> linarith
  have hOut : I.card - k ≤ (I.filter fun l => (E l).1 = v).card := by
    have hsub : I ⊆ (I.filter fun l => (E l).1 = v) ∪ (univ.filter fun l => (E l).2 = v) := by
      intro l hi
      rcases (mem_filter.mp hi).2 with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  obtain ⟨L,hL,hc⟩ := exists_subset_card_eq hOut
  have hli := hL.trans (filter_subset _ _)
  let R := I \ L
  have hR : R.card = k := by rw [card_sdiff_of_subset hli,hc]; omega
  change I.card ≤ 2*k at hd
  refine ⟨D,R,L,hR,by omega,hD,fun l hr => (mem_filter.mp (mem_sdiff.mp hr).1).2,?_,?_⟩
  · intro l h
    have ht' := (mem_filter.mp (hL h)).2
    exact ⟨ht',fun h' => hl l (ht'.trans h'.symm)⟩
  intro u
  have heq : (∑ i : R, u i) = ∑ l ∈ R, u l := sum_attach R u
  rw [heq,add_assoc]
  unfold R D
  rw [sum_sdiff hli,sum_sdiff (subset_univ I)]

lemma pair_counts [Fintype β] [DecidableEq β] (v : Fin n) (E : β → Fin n × Fin n)
    (D R L : Finset β)
    (hD : ∀ l ∈ D, (E l).1 ≠ v ∧ (E l).2 ≠ v)
    (hR : ∀ l ∈ R, (E l).1 = v ∨ (E l).2 = v)
    (hL : ∀ l ∈ L, (E l).1 = v ∧ (E l).2 ≠ v)
    (hdec : ∀ u : β → ℤ, (∑ l, u l) = (∑ l ∈ D, u l) + (∑ i : R, u i) + ∑ l ∈ L, u l)
    (f : R → Fin n) (hf : ∀ i, f i = if (E i).1 = v then (E i).2 else (E i).1)
    (O : Finset ↥R) (ho : ∀ i : R, i ∈ O ↔ (E i).1 = v)
    (X : Finset (Fin n)) (hx : v ∉ X) :
    (∑ l, if (E l).1 ∈ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) =
      (∑ l ∈ D, if (E l).1 ∈ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) ∧
    (∑ l, if (E l).1 ∈ insert v X ∧ (E l).2 ∈ insert v X then (1:ℤ) else 0) =
      (∑ l ∈ D, if (E l).1 ∈ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) +
      (∑ i, if f i ∈ insert v X then (1:ℤ) else 0) +
      (∑ l ∈ L, if (E l).2 ∈ X then (1:ℤ) else 0) ∧
    (∑ l, if (E l).2 ∈ X then (1:ℤ) else 0) =
      (∑ l ∈ D, if (E l).2 ∈ X then (1:ℤ) else 0) +
      (∑ i, if i ∈ O ∧ f i ∈ X then (1:ℤ) else 0) +
      (∑ l ∈ L, if (E l).2 ∈ X then (1:ℤ) else 0) := by
  constructor
  · rw [hdec]
    have hz : (∑ i : R, if (E i).1 ∈ X ∧ (E i).2 ∈ X then (1:ℤ) else 0) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rcases hR i i.property with h|h <;> simp [h,hx]
    rw [hz,add_zero,add_eq_left]
    exact sum_eq_zero fun l hl => by simp [(hL l hl).1,hx]
  constructor
  · rw [hdec]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)) (sum_congr rfl ?_)
    · intro l hl; simp [(hD l hl).1,(hD l hl).2]
    · intro i _
      rw [hf]
      rcases hR i i.property with h|h
      · simp [h]
      by_cases h' : (E i).1 = v <;> simp [h,h']
    · intro l hl; simp [(hL l hl).1,(hL l hl).2]
  rw [hdec]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (sum_congr rfl ?_)) rfl
  intro i _
  simp only [hf,ho]
  rcases hR i i.property with h|h
  · simp [h]
  by_cases h' : (E i).1 = v <;> simp [h,h',hx]

/- A sparse directed graph of deficiency one. Every vertex of degree
    at most 2k with one unit of headroom can be isolated. -/
set_option maxHeartbeats 4000000 in
lemma isolate [Fintype β] [DecidableEq β] (v : Fin n) (E : β → Fin n × Fin n)
    (hn : 2 ≤ n) (hl : ∀ l, (E l).1 ≠ (E l).2)
    (ht : (Fintype.card β:ℤ) = (k+1:ℤ)*(n-1)-1)
    (hs : ∀ X : Finset (Fin n), X.Nonempty →
      (∑ l, if (E l).1 ∈ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) ≤
        (k+1:ℤ)*(X.card-1) - (if X.card = 1 then 0 else 1))
    (hv : ∀ x, (univ.filter fun l => (E l).2 = x).card +
      (if v = x then 1 else 0) ≤ k+1)
    (hd : (univ.filter fun l => (E l).1 = v ∨ (E l).2 = v).card ≤ 2*k) :
    ∃ (F : Finset β) (h : Fin n → ℕ), F.card + 2 = n ∧
      (∀ l ∈ F, (E l).1 ≠ v ∧ (E l).2 ≠ v) ∧
      (∀ l ∈ F, ∀ t ∈ F, (E l).2 = (E t).2 → l = t) ∧
      (∀ l ∈ F, h (E l).1 < h (E l).2) ∧
      (∀ x, ((univ \ F).filter fun l => (E l).2 = x).card ≤ k) ∧
      ∀ X : Finset (Fin n), X.Nonempty →
        (∑ l ∈ univ \ F, if (E l).1 ∈ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) ≤
          (k:ℤ)*(X.card-1) := by
  have hxv := hv v
  simp only [if_true] at hxv
  obtain ⟨D,R,L,hk,hlk,hD,hR,hL,hdec⟩ :=
    decompose_links v E hn hl ht hs (by omega) hd
  let f (i : R) := if (E i).1 = v then (E i).2 else (E i).1
  let O := univ.filter fun i : R => (E i).1 = v
  have hf (i : R) : f i ≠ v := by
    unfold f
    split
    · next h => exact fun hh => hl i (h.trans hh.symm)
    assumption
  have H (X : Finset (Fin n)) (hx : v ∉ X) :=
    pair_counts v E D R L hD hR hL hdec f (fun _ => rfl) O (by simp [O]) X hx
  have hka : Fintype.card ↥R = k := by simpa using hk
  let I (X : Finset (Fin n)) := ∑ l ∈ D, if (E l).1 ∈ X ∧ (E l).2 ∈ X then (1:ℤ) else 0
  let A (X : Finset (Fin n)) := (k+1:ℤ)*(X.card-1) - I X
  have ha (X) (hx : v ∉ X) (hne : X.Nonempty) : 0 ≤ A X := by
    have he := hs X hne
    rw [(H X hx).1] at he
    unfold A I
    split at he <;> omega
  have hsub (X Y) (_ : v ∉ X) (_ : v ∉ Y) (_ : (X ∩ Y).Nonempty) :
      A (X ∪ Y) + A (X ∩ Y) ≤ A X + A Y := by
    have hc : ((X ∪ Y).card:ℤ) + (X ∩ Y).card = X.card + (Y.card:ℤ) := by
      exact_mod_cast card_union_add_card_inter X Y
    have hh : I X + I Y ≤ I (X ∪ Y) + I (X ∩ Y) := by
      unfold I
      rw [← sum_add_distrib,← sum_add_distrib]
      exact sum_le_sum fun l _ => inside_super _ _ _ _
    unfold A
    linarith only [hh,congrArg ((k+1:ℤ)*·) hc]
  have ha' (X) (hx : v ∉ X) (hne : X.Nonempty) :
      (∑ i, if f i ∈ X then (1:ℤ) else 0) +
      (∑ l ∈ L, if (E l).2 ∈ X then (1:ℤ) else 0) ≤ Fintype.card ↥R + A X := by
    have he := hs (insert v X) (insert_nonempty _ _)
    rw [(H X hx).2.1,card_insert_of_notMem hx,if_neg (by have := card_pos.mpr hne; omega),
      Nat.cast_add,Nat.cast_one] at he
    have eq : (∑ i, if f i ∈ insert v X then (1:ℤ) else 0) =
        ∑ i, if f i ∈ X then (1:ℤ) else 0 := by simp [hf]
    rw [eq] at he
    rw [hka]
    unfold A I
    linarith only [he]
  obtain ⟨g,hg⟩ := match_slots v f A ha hsub L (fun l => (E l).2)
    (fun l h => (hL _ h).2) (by omega) ha'
  let b (x : Fin n) := if x = v then 0 else k+1 - (univ.filter fun l => (E l).2 = x).card
  have bv : b v = 0 := by simp [b]
  have hb (X : Finset (Fin n)) (hx : v ∉ X) :
      (∑ x ∈ X, (b x:ℤ)) + (∑ l ∈ D, if (E l).2 ∈ X then (1:ℤ) else 0) +
      (∑ i, if i ∈ O ∧ f i ∈ X then (1:ℤ) else 0) +
      (∑ i, if g i ∈ X then (1:ℤ) else 0) = (k+1:ℤ)*X.card := by
    rw [(hg X hx).1,add_assoc,add_assoc,← add_assoc (∑ l ∈ D, _),← (H X hx).2.2,
      ← head_sum,← sum_add_distrib]
    calc
      _ = ∑ _x ∈ X, (k+1:ℤ) := by
        refine sum_congr rfl fun x h => ?_
        have he : x ≠ v := ne_of_mem_of_not_mem h hx
        have := hv x
        simp only [b,if_neg he]
        omega
      _ = _ := by simp [mul_comm]
  have htotal : (∑ x, b x) + O.card = k+1 := by
    let U := univ.erase v
    have hX : v ∉ U := by simp [U]
    have he := hb U hX
    rw [(hg U hX).1] at he
    have hbU : ∑ x ∈ U, (b x:ℤ) = ((∑ x, b x : ℕ):ℤ) := by
      rw [← add_sum_erase _ b (mem_univ v),bv,zero_add,Nat.cast_sum]
    have hDU : (∑ l ∈ D, if (E l).2 ∈ U then (1:ℤ) else 0) = D.card := by
      rw [sum_boole,filter_true_of_mem (fun l h => by simp [U,(hD _ h).2])]
    have hLU : (∑ l ∈ L, if (E l).2 ∈ U then (1:ℤ) else 0) = L.card := by
      rw [sum_boole,filter_true_of_mem (fun l h => by simp [U,(hL _ h).2])]
    have hOU : (∑ i, if i ∈ O ∧ f i ∈ U then (1:ℤ) else 0) = O.card := by
      rw [sum_boole,show (univ.filter fun i => i ∈ O ∧ f i ∈ U) = O by ext; simp [U,hf]]
    have hc : (U.card:ℤ) = n-1 := by
      have h : U.card+1=n := by simpa only [card_univ,Fintype.card_fin] using card_erase_add_one (mem_univ v)
      omega
    rw [hbU,hDU,hLU,hOU,hc] at he
    have hnum := hdec (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,hka] at hnum
    omega
  obtain ⟨F,r,t,hFD,hrv,hbr,hsize,hroot,hinj,hht,hsp⟩ :=
    split_pack hn v E D f g O b bv htotal hka hb (fun X hx hne => by
      have := (hg X hx).2 hne
      unfold A I at this
      omega)
  have havoid : ∀ l ∈ F, (E l).1 ≠ v ∧ (E l).2 ≠ v := fun l h => hD l (hFD h)
  refine ⟨F,t,hsize,havoid,hinj,hht,?_,?_⟩
  · intro x
    have he := hv x
    have hle := card_le_card (filter_subset_filter (fun l => (E l).2 = x)
      (sdiff_subset : univ \ F ⊆ univ))
    by_cases h : x = v
    · subst x; omega
    by_cases hr : x = r
    · subst x; unfold b at hbr; split at hbr <;> omega
    have hcov := head_image E F {v,r} (by simpa [hrv.symm] using hsize)
      (fun l hh => by simp [(havoid _ hh).2,hroot l hh]) hinj
    have hm : x ∈ F.image (fun l => (E l).2) := by rw [hcov];simp [h,hr]
    obtain ⟨l,hl,hx⟩ := mem_image.mp hm
    have hss : ((univ \ F).filter fun l => (E l).2 = x) ⊂
        (univ.filter fun l => (E l).2 = x) := by
      refine ⟨filter_subset_filter _ sdiff_subset,fun hsub => ?_⟩
      exact (mem_sdiff.mp (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ l,hx⟩))).1).2 hl
    have := card_lt_card hss
    omega
  intro Y hy
  let u (X : Finset (Fin n)) (l : β) : ℤ := if (E l).1 ∈ X ∧ (E l).2 ∈ X then 1 else 0
  have hadd (X) := sum_sdiff (f := u X) (subset_univ F)
  by_cases hvY : v ∈ Y
  · let X := Y.erase v
    have hx : v ∉ X := notMem_erase _ _
    have hY : Y = insert v X := (insert_erase hvY).symm
    rw [hY]
    by_cases hne : X.Nonempty
    · have hp := hsp X hx hne
      have hsum := hadd (insert v X)
      have hfoo : (∑ l ∈ F, u (insert v X) l) = ∑ l ∈ F, u X l := by
        refine sum_congr rfl fun l h => ?_
        simp [u,(havoid l h).1,(havoid l h).2]
      rw [hfoo] at hsum
      unfold u at hsum
      rw [(H X hx).2.1,← (hg X hx).1] at hsum
      have hcount : (∑ i, if f i ∈ insert v X then (1:ℤ) else 0) +
          (∑ i, if g i ∈ X then (1:ℤ) else 0) ≤
          k + (∑ i, if f i ∈ X ∧ g i ∈ X then (1:ℤ) else 0) := by
        rw [← sum_add_distrib,show (k:ℤ) = ∑ _i : R, (1:ℤ) by simp [hk],← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        simp only [mem_insert,hf,false_or]
        by_cases h₁ : f i ∈ X <;> by_cases h₂ : g i ∈ X <;> simp [h₁,h₂]
      rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
      linarith only [hcount,hp,hsum]
    rw [not_nonempty_iff_eq_empty.mp hne]
    simp only [insert_empty_eq,card_singleton,Nat.cast_one,sub_self,mul_zero]
    apply le_of_eq
    exact sum_eq_zero fun l _ => if_neg (by
      simp only [mem_singleton]
      exact fun h => hl l (h.1.trans h.2.symm))
  have hp := hsp Y hvY hy
  have hsum := hadd Y
  unfold u at hsum
  rw [(H Y hvY).1] at hsum
  have hnon := sum_nonneg (s := univ) (f := fun i =>
    if f i ∈ Y ∧ g i ∈ Y then (1:ℤ) else 0) fun i _ => by split <;> omega
  omega

/- In each rooted component grow at most d links. If each growth stops
   early, the resulting c-1 trees cover the whole forest, impossible. -/
set_option maxHeartbeats 1200000 in
lemma extract_tree (E : β → Fin n × Fin n) (F : Finset β) (h : Fin n → ℕ)
    (Z : Finset (Fin n)) (v : Fin n) (hz : F.image (fun l => (E l).2) = univ \ Z)
    (hv : ∀ l ∈ F, (E l).1 ≠ v ∧ (E l).2 ≠ v)
    (hh : ∀ l ∈ F, h (E l).1 < h (E l).2)
    (hd : (Z.erase v).card * (d-1) < F.card) :
    ∃ r ∈ Z, ∃ W ⊆ F, W.card = d ∧
      ∀ l ∈ W, (E l).1 ∈ insert r (W.image fun j => (E j).2) := by
  by_contra! hn
  let ok (r : Fin n) (W : Finset β) :=
    W.card ≤ d ∧ ∀ l ∈ W, (E l).1 ∈ insert r (W.image fun j => (E j).2)
  have grow (r : Fin n) (hr : r ∈ Z.erase v) :
      ∃ W ⊆ F, W.card ≤ d-1 ∧ ∀ l ∈ F,
        (E l).1 ∈ insert r (W.image fun j => (E j).2) → l ∈ W := by
    let S := F.powerset.filter (ok r)
    have he : ∅ ∈ S := by simp [S,ok]
    obtain ⟨W,hw,hmax⟩ := S.exists_max_image card ⟨_,he⟩
    obtain ⟨hs,hc,ht⟩ := mem_filter.mp hw
    have hsub := mem_powerset.mp hs
    have hlt : W.card < d := by
      by_contra! hx
      obtain ⟨l,hl,hn⟩ := hn r (mem_of_mem_erase hr) W hsub (by omega)
      exact hn (ht _ hl)
    refine ⟨W,hsub,by omega,?_⟩
    intro l hl htl
    by_contra hne
    have hnew : insert l W ∈ S := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hl hsub),?_,?_⟩
      · rw [card_insert_of_notMem hne];omega
      intro j hj
      refine insert_subset_insert r (image_mono (fun j => (E j).2) (subset_insert l W)) ?_
      rcases mem_insert.mp hj with rfl|hj
      · exact htl
      exact ht _ hj
    have he := hmax _ hnew
    rw [card_insert_of_notMem hne] at he
    omega
  choose! W hW using grow
  have cov (m : ℕ) (l : β) (hl : l ∈ F) (hle : h (E l).1 ≤ m) :
      ∃ r ∈ Z.erase v, l ∈ W r := by
    induction m using Nat.strong_induction_on generalizing l with
    | h m ih =>
      by_cases hx : (E l).1 ∈ Z
      · have hr := mem_erase.mpr ⟨(hv _ hl).1,hx⟩
        exact ⟨_,hr,(hW _ hr).2.2 l hl (mem_insert_self _ _)⟩
      have hx' : (E l).1 ∈ F.image (fun i => (E i).2) := by rw [hz];simp [hx]
      obtain ⟨j,hj,hjl⟩ := mem_image.mp hx'
      have hlt := hh _ hj
      rw [hjl] at hlt
      obtain ⟨r,hr,hm⟩ := ih _ (lt_of_lt_of_le hlt hle) _ hj le_rfl
      exact ⟨r,hr,(hW _ hr).2.2 l hl (mem_insert_of_mem (mem_image.mpr ⟨j,hm,hjl⟩))⟩
  have hsub : F ⊆ (Z.erase v).biUnion W := fun l hl => mem_biUnion.mpr (cov _ l hl le_rfl)
  apply hd.not_ge
  calc
    F.card ≤ _ := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _r ∈ Z.erase v, (d-1) := sum_le_sum fun r hr => (hW _ hr).2.1
    _ = _ := by simp

lemma mixed_bound (G : MixedGraph n e a) (z : Fin e → Bool)
    (W : Links e a) (P : Finset (Finset (Fin n))) (hp : subpartition P) :
    (∑ X ∈ P, ∑ l ∈ univ \ W, if (direction G z l).1 ∉ X ∧
       (direction G z l).2 ∈ X then (1:ℤ) else 0) ≤
      ((univ.filter fun i : Fin e => Sum.inl i ∉ W ∧
          ∃ X ∈ P, ((G.ends (.inl i)).1 ∈ X) ≠ ((G.ends (.inl i)).2 ∈ X)).card : ℤ) +
      (∑ X ∈ P, ((univ.filter fun i : Fin a => Sum.inr i ∉ W ∧
          (G.ends (.inr i)).1 ∉ X ∧ (G.ends (.inr i)).2 ∈ X).card:ℤ)) := by
  rw [show univ \ W = univ.filter fun l => l ∉ W by ext;simp]
  simp only [sum_filter,Fintype.sum_sum_type,sum_add_distrib]
  apply add_le_add
  · rw [sum_comm, ← sum_boole]
    refine sum_le_sum fun i _ => ?_
    by_cases h : Sum.inl i ∈ W
    · simp [h]
    simp only [h,not_false_eq_true,if_true,true_and,sum_boole]
    let x := (direction G z (.inl i)).1
    let y := (direction G z (.inl i)).2
    let S := P.filter fun X => x ∉ X ∧ y ∈ X
    have hu : S.card ≤ 1 := by
      apply card_le_one.mpr
      intro X hX Y hY
      obtain ⟨hx,_,hx'⟩ := mem_filter.mp hX
      obtain ⟨hy,_,hy'⟩ := mem_filter.mp hY
      by_contra hne
      exact disjoint_left.mp (hp.2 X hx Y hy hne) hx' hy'
    by_cases he : S.Nonempty
    · obtain ⟨X,hX⟩ := he
      obtain ⟨hx,hx',hy'⟩ := mem_filter.mp hX
      have hs : ∃ X ∈ P, ((G.ends (.inl i)).1 ∈ X) ≠ ((G.ends (.inl i)).2 ∈ X) := by
        refine ⟨X,hx,?_⟩
        cases hi : z i <;> simp [x,y,direction,hi] at hx' hy' <;> simp [hx',hy']
      rw [if_pos hs]
      exact_mod_cast hu
    have : S.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
    change (S.card:ℤ) ≤ _
    rw [this];split <;> simp
  refine sum_le_sum fun X _ => ?_
  rw [← sum_boole]
  refine sum_le_sum fun i _ => ?_
  by_cases h : Sum.inr i ∈ W
  · simp [h]
  simp only [h,not_false_eq_true,true_and,if_true]
  exact le_rfl

lemma complement_cut (E : β → Fin n × Fin n) (D : Finset β)
    (ht : (D.card:ℤ) = k*(n-1:ℤ))
    (hi : ∀ x, (D.filter fun l => (E l).2 = x).card ≤ k)
    (hs : ∀ X : Finset (Fin n), X.Nonempty →
        (∑ l ∈ D, if (E l).1 ∈ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) ≤ (k:ℤ)*(X.card-1))
    (P : Finset (Finset (Fin n))) (hp : subpartition P) :
    (k:ℤ)*(P.card-1:ℕ) ≤
      ∑ X ∈ P, ∑ l ∈ D, if (E l).1 ∉ X ∧ (E l).2 ∈ X then (1:ℤ) else 0 := by
  by_cases hne : P.Nonempty
  · let b (x : Fin n) := (k:ℤ) - (D.filter fun l => (E l).2 = x).card
    have hpos (x) : 0 ≤ b x := by unfold b;exact sub_nonneg.mpr (by exact_mod_cast hi x)
    have htotal : ∑ x, b x = k := by
      unfold b
      rw [sum_sub_distrib,head_sum]
      simp only [mem_univ,if_true,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin]
      linarith
    have hsum : (∑ X ∈ P, ∑ x ∈ X, b x) ≤ k := by
      rw [← sum_biUnion (t := fun X => X) (show Set.PairwiseDisjoint (↑P) (fun X => X) from
          fun X hx Y hy hne => hp.2 X hx Y hy hne),← htotal]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hpos x
    have hl := sum_le_sum (s := P) (f := fun _ => (k:ℤ))
      (g := fun X => (∑ x ∈ X, b x) +
        ∑ l ∈ D, if (E l).1 ∉ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) (by
          intro X hx
          dsimp only [b]
          rw [sum_sub_distrib,head_sum,sum_const,nsmul_eq_mul]
          linarith only [hs X (hp.1 X hx),cut_account E D X])
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hl
    rw [Nat.cast_sub (card_pos.mpr hne),Nat.cast_one]
    linarith only [hl,hsum]
  simp [not_nonempty_iff_eq_empty.mp hne]

set_option maxHeartbeats 1600000 in
lemma supply_seed (G : MixedGraph n e a) (k d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (ht : (e:ℤ)+a = k*(n-1:ℤ) + n - (1 + ((n-2)/d:ℕ)))
    (hcert : ∃ (z : Fin e → Bool) (v : Fin n) (F : Links e a) (h : Fin n → ℕ),
      let E := direction G z
      F.card + (1+(n-2)/d) = n ∧
      (∀ l ∈ F, (E l).1 ≠ v ∧ (E l).2 ≠ v) ∧
      (∀ l ∈ F, ∀ t ∈ F, (E l).2 = (E t).2 → l = t) ∧
      (∀ l ∈ F, h (E l).1 < h (E l).2) ∧
      (∀ x, ((univ \ F).filter fun l => (E l).2 = x).card ≤ k) ∧
      ∀ X : Finset (Fin n), X.Nonempty →
        (∑ l ∈ univ \ F, if (E l).1 ∈ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) ≤
          (k:ℤ)*(X.card-1)) :
    ∃ (W : Links e a) (z : Fin e → Bool) (r : Fin n) (t : Fin n → ℕ)
        (Z : Finset (Fin n)),
      let E := direction G z
      let Y := W.image fun i => (E i).2
      W.card = d ∧ Y.card = d ∧ Z.card = 1+(n-2)/d ∧ r ∈ Z ∧ Disjoint Y Z ∧
      (∀ i ∈ W, (E i).1 ∈ insert r Y ∧ t (E i).1 < t (E i).2) ∧
      ∀ Q, subpartition Q →
        k*(Q.card-1) + (Q.filter fun X => Disjoint X (Z ∪ Y)).card ≤
        (Finset.univ.filter fun i : Fin e => Sum.inl i ∉ W ∧
          ∃ X ∈ Q, ((G.ends (.inl i)).1 ∈ X) ≠ ((G.ends (.inl i)).2 ∈ X)).card +
        ∑ X ∈ Q, (Finset.univ.filter fun i : Fin a => Sum.inr i ∉ W ∧
          (G.ends (.inr i)).1 ∉ X ∧ (G.ends (.inr i)).2 ∈ X).card := by
  obtain ⟨z,v,F,h,hc,hv,hi,hh,hdeg,hsp⟩ := hcert
  let E := direction G z
  let p (l) := (E l).2
  let Z := univ \ F.image p
  have hinj : Set.InjOn p ↑F := fun l hl t ht => hi l hl t ht
  have hZ : Z.card = 1+(n-2)/d := by
    unfold Z
    rw [card_sdiff_of_subset (subset_univ _),card_image_iff.mpr hinj,card_univ,Fintype.card_fin]
    exact Nat.sub_eq_of_eq_add (hc.symm.trans (Nat.add_comm _ _))
  have hroot (l) (hl : l ∈ F) : p l ∉ Z := fun hx =>
    (mem_sdiff.mp hx).2 (mem_image_of_mem _ hl)
  have hsize : F.card + Z.card = n := by omega
  have hz := head_image E F Z hsize hroot hi
  have hvz : v ∈ Z := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hm
    obtain ⟨l,hl,he⟩ := mem_image.mp hm
    exact (hv _ hl).2 he
  have hlt : (Z.erase v).card * (d-1) < F.card := by
    have he : (Z.erase v).card = (n-2)/d := by have := card_erase_add_one hvz;omega
    rw [he]
    have haux (c : ℕ) (hc' : F.card + (1+c) = n) (hle : c*d ≤ n-2) : c*(d-1) < F.card := by
      have hlo := Nat.mul_le_mul_left c hd
      rw [Nat.mul_sub,Nat.mul_one]
      omega
    exact haux _ hc (Nat.div_mul_le_self (n-2) d)
  obtain ⟨r,hr,W,hW,hwd,hwt⟩ := extract_tree E F h Z v hz hv hh hlt
  let Y := W.image p
  have hy : Y.card = d := (card_image_iff.mpr (hinj.mono hW)).trans hwd
  have hdis : Disjoint Y Z := by
    apply disjoint_left.mpr
    intro x hx
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
    exact hroot _ (hW hl)
  refine ⟨W,z,r,h,Z,hwd,hy,hZ,hr,hdis,fun l hl => ⟨hwt l hl,hh _ (hW hl)⟩,?_⟩
  intro P hp
  have hres : ((univ \ F).card:ℤ) = k*(n-1:ℤ) := by
    have hsum := card_sdiff_add_card_eq_card (subset_univ F)
    rw [card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hsum
    omega
  have hcut := complement_cut E (univ \ F) hres hdeg hsp P hp
  have hrest : (F \ W).card + (Z ∪ Y).card = n := by
    rw [card_sdiff_of_subset hW,card_union_of_disjoint hdis.symm]
    have := card_le_card hW
    omega
  have hfree (l) (hl : l ∈ F \ W) : (E l).2 ∉ Z ∪ Y := by
    obtain ⟨hf,hw⟩ := mem_sdiff.mp hl
    intro hx
    rcases mem_union.mp hx with hx|hx
    · exact hroot _ hf hx
    obtain ⟨j,hj,he⟩ := mem_image.mp hx
    exact hw ((hi j (hW hj) l hf he) ▸ hj)
  have hbonus := sum_le_sum (s := P) fun X hx =>
    enter_color E (F \ W) (Z ∪ Y) hrest hfree
      (fun l hl j hj => hi l (mem_sdiff.mp hl).1 j (mem_sdiff.mp hj).1)
      h (fun l hl => hh _ (mem_sdiff.mp hl).1) X (hp.1 X hx)
  rw [sum_boole] at hbonus
  have hmix := mixed_bound G z W P hp
  have heq : (univ \ W) = (univ \ F) ∪ (F \ W) := by
    ext l
    by_cases h : l ∈ F
    · simp [h]
    simp [h,mt (@hW l) h]
  have hdj : Disjoint (univ \ F) (F \ W) := disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  rw [heq] at hmix
  simp only [sum_union hdj,sum_add_distrib] at hmix
  have he := (add_le_add hcut hbonus).trans hmix
  exact_mod_cast he

lemma high_order (G : MixedGraph n e a)
    (ht : (e:ℤ)+a = (k+1:ℤ)*(n-1) - 1)
    (hmin : ∀ v, 2*k < (univ.filter fun l => (G.ends l).1 = v ∨ (G.ends l).2 = v).card) :
    2*k+4 ≤ n := by
  have hh (l : Sum (Fin e) (Fin a)) :
      (∑ v, if (G.ends l).1 = v ∨ (G.ends l).2 = v then (1:ℤ) else 0) = 2 := by
    rw [sum_boole,show (univ.filter fun v => (G.ends l).1 = v ∨ (G.ends l).2 = v) =
      {(G.ends l).1,(G.ends l).2} by ext; simp [eq_comm]]
    simp [G.loopless l]
  have h := sum_le_sum (s := univ) (f := fun _ => 2*(k:ℤ)+1)
    (g := fun v => ∑ l, if (G.ends l).1 = v ∨ (G.ends l).2 = v then (1:ℤ) else 0) (by
      intro v _
      rw [sum_boole]
      exact_mod_cast hmin v)
  rw [sum_comm] at h
  simp only [hh,sum_const,nsmul_eq_mul,card_univ,Fintype.card_sum,Fintype.card_fin,Nat.cast_add] at h
  have he : 2*(k:ℤ)+4 ≤ n := by linarith only [h,ht]
  exact_mod_cast he

/-- Only the high minimum degree case of deficiency one. There is no
    parameter d or partition inequality here. The orientation for a
    given vertex only needs one unit of spare capacity there. -/
def H1 : Prop :=
  ∀ (n e a k : ℕ) (G : MixedGraph n e a), 1 ≤ k → 2*k+4 ≤ n →
    (e:ℤ)+a = (k+1:ℤ)*(n-1)-1 →
    (∀ v, 2*k < (univ.filter fun l => (G.ends l).1 = v ∨ (G.ends l).2 = v).card) →
    (∀ X : Finset (Fin n), X.Nonempty →
      (∑ l, if (G.ends l).1 ∈ X ∧ (G.ends l).2 ∈ X then (1:ℤ) else 0) ≤
        (k+1:ℤ)*(X.card-1) - (if X.card = 1 then 0 else 1)) →
    (∀ v : Fin n, ∃ z, ∀ x, (univ.filter fun l => (direction G z l).2 = x).card +
      (if v = x then 1 else 0) ≤ k+1) →
    ∃ (z : Fin e → Bool) (v : Fin n) (F : Links e a) (h : Fin n → ℕ),
      let E := direction G z
      F.card + 2 = n ∧
      (∀ l ∈ F, (E l).1 ≠ v ∧ (E l).2 ≠ v) ∧
      (∀ l ∈ F, ∀ t ∈ F, (E l).2 = (E t).2 → l = t) ∧
      (∀ l ∈ F, h (E l).1 < h (E l).2) ∧
      (∀ x, ((univ \ F).filter fun l => (E l).2 = x).card ≤ k) ∧
      ∀ X : Finset (Fin n), X.Nonempty →
        (∑ l ∈ univ \ F, if (E l).1 ∈ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) ≤
          (k:ℤ)*(X.card-1)

/-- Higher deficiency. The stronger isolated-vertex selection suggested
    by Harry-Jing. Only the sparse complement and its head bounds need
    to be checked. No spanning trees or component size test occur. -/
def H2 : Prop :=
  ∀ (n e a k d : ℕ) (G : MixedGraph n e a), 2 ≤ n → 1 ≤ k → 2 ≤ d →
    2 ≤ (n-2)/d → n ≤ d*(1+(n-2)/d) →
    (e:ℤ)+a = (k+1:ℤ)*(n-1) - ((n-2)/d:ℕ) →
    (∀ Q : Finset (Finset (Fin n)), subpartition Q → 2 ≤ Q.card →
      (k*d+(d-1))*(Q.card-1) < d*crossing G Q) →
    (∀ Q : Finset (Finset (Fin n)), subpartition Q → Q.card < n →
      k*(Q.card-1) + Q.card ≤ crossing G Q + (n-2)/d) →
    ∃ (z : Fin e → Bool) (v : Fin n) (F : Links e a) (h : Fin n → ℕ),
      let E := direction G z
      F.card + (1+(n-2)/d) = n ∧
      (∀ l ∈ F, (E l).1 ≠ v ∧ (E l).2 ≠ v) ∧
      (∀ l ∈ F, ∀ t ∈ F, (E l).2 = (E t).2 → l = t) ∧
      (∀ l ∈ F, h (E l).1 < h (E l).2) ∧
      (∀ x, ((univ \ F).filter fun l => (E l).2 = x).card ≤ k) ∧
      ∀ X : Finset (Fin n), X.Nonempty →
        (∑ l ∈ univ \ F, if (E l).1 ∈ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) ≤
          (k:ℤ)*(X.card-1)

theorem main : H1 → H2 → OMA.R_arxiv_2511_18952_R3.H1 := by
  intro high many n e a k d G hn hk hd hc hnd hden P hp hcrit
  obtain ⟨hP,_,_,he,hm⟩ := hcrit
  rw [total_links G P hP hp,hp] at he
  rw [hp] at hm
  have ht : (e:ℤ)+a = k*(n-1:ℤ) + n - (1 + ((n-2)/d:ℕ)) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) he
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n)] at h
    push_cast at h
    omega
  apply supply_seed G k d hn hd ht
  by_cases hc' : (n-2)/d = 1
  · rw [hc'] at hm ht ⊢
    have ht' : (e:ℤ)+a = (k+1:ℤ)*(n-1)-1 := by push_cast at ht;linarith
    have hm' (Q) (hq : subpartition Q) (hl : Q.card < n) :
        (k:ℤ)*(Q.card-1:ℤ) + Q.card ≤ (crossing G Q : ℤ) + 1 := by
      have hh := hm Q hq hl
      by_cases h : 1 ≤ Q.card
      · have hi := (Nat.cast_le (α := ℤ)).mpr hh
        rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub h] at hi
        push_cast at hi
        exact hi
      rw [show Q.card = 0 by omega]
      simp
      omega
    have choose (v : Fin n) := choose_heads G v hm' ht'
    by_cases hmin : ∀ v, 2*k < (univ.filter fun l =>
        (G.ends l).1 = v ∨ (G.ends l).2 = v).card
    · refine high n e a k G hk (high_order G ht' hmin) ht' hmin ?_ choose
      intro X hx
      have hdflt : direction G (fun _ => false) = G.ends := by
        funext i
        cases i <;> rfl
      have hs := sparse_row G (fun _ => false) hm' ht' X hx
      rw [hdflt] at hs
      exact hs
    push Not at hmin
    obtain ⟨v,hv⟩ := hmin
    obtain ⟨z,hz⟩ := choose v
    have hloop (l) : (direction G z l).1 ≠ (direction G z l).2 := by
      cases l with
      | inr i => exact G.loopless _
      | inl i =>
        cases hi : z i
        · simpa [direction,hi] using G.loopless (.inl i)
        simpa [direction,hi] using (G.loopless (.inl i)).symm
    have hdeg : (univ.filter fun l =>
        (direction G z l).1 = v ∨ (direction G z l).2 = v).card ≤ 2*k := by
      apply le_trans _ hv
      apply card_le_card
      intro l h
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have hh := (mem_filter.mp h).2
      cases l with
      | inr i => exact hh
      | inl i => cases hi : z i <;> simpa [direction,hi,or_comm] using hh
    obtain ⟨F,t,hF⟩ := isolate v (direction G z) hn hloop (by simpa using ht')
      (sparse_row G z hm' ht') hz hdeg
    exact ⟨z,v,F,t,hF⟩
  exact many n e a k d G hn hk hd (by omega) hnd (by linarith only [ht]) hden hm

end OMA.R_arxiv_2511_18952_R3_H1_R1

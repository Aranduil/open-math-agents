import OMAReductions.R_neural_code_max_closed_dimension_grows_R1_H1_R2_H1_R1

-- Credit: @sashaMSU
-- Source: https://arxiv.org/abs/2111.01010
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403950
-- The selection argument and the one-swap charging scheme are adapted
-- from @PythonProgrammer77, building on the reduction by @iKzN.
-- Source: https://github.com/PythonProgrammer77/open-math-agents/tree/af5f06905374723805e6af2be8052a74084fc1a0/research/closed-dimension-many
-- Source: https://github.com/PythonProgrammer77/open-math-agents/tree/bfc45b8bd825770491a81c877455462a6ba0499d/research/closed-dimension-six

/-!
## Selecting tags from an antichain

Write n = m + 1 and W = choose(m, m/2). We use only the assumptions
|F| > W and |B| + m > W on the sizes of the antichain and its marked part.

For n ≥ 9, choose one private letter j per marked word M. Group by j and
r = |M| - 1. In a class H, a tag comes from a set of r+1 letters other than j
whose r-subsets all occur as M minus j. Dropping one of five colors of tags
gives the desired saving if H has many words and few outgoing swaps
(compress_class). The edge expansion estimate (johnson_bound) is proved by
averaging over permutations. The Ahlswede–Zhang identity reserves mass
for each marked word and its chosen deletion. Charge outgoing swaps to
the remaining boundary edges to force a large central class with small
boundary (ledger_nat, large_class, class_cost). The numerical estimates
room and affordable finish this case, including n = 9 and n = 10.

For n = 6, maximize a family mask over relabelings. A certified search
bounds both the number of words and the number that can still have a
private deletion. The search leaves fifteen possible families. Each has
a direct witness for the two-tag intersection condition (finals_ok).
-/

namespace PrivateTags
open Finset
variable {n : ℕ}

def layers (j : Fin n) (r : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun M => j ∈ M ∧ M.card = r+1

def marked (B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n)
    (j : Fin n) (r : ℕ) :=
  B.filter fun M => lab M = j ∧ M.card = r+1

def outgoing (j : Fin n) (r : ℕ) (H : Finset (Finset (Fin n))) :=
  (H ×ˢ (layers j r \ H)).filter fun e => (e.1 \ e.2).card = 1

def freeFaces (F B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n) :=
  univ.filter fun T => (∃ M ∈ F, T ⊆ M) ∧ T ∉ F ∧ (∀ M ∈ B, T ≠ M.erase (lab M))

def labelsOk (F B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n) : Prop :=
  B ⊆ F ∧ ∀ M ∈ B, lab M ∈ M ∧ ∀ N ∈ F, M.erase (lab M) ⊆ N → N = M

end PrivateTags

namespace PrivateTags
open Finset
variable {n : ℕ} {U : Finset (Finset (Fin n))} {M : Finset (Fin n)}

/-- Color a tag by the sum of its labels modulo five. -/
def hue (T : Finset (Fin n)) : Fin 5 :=
  ⟨(∑ i ∈ T, i.val) % 5, Nat.mod_lt _ (by decide)⟩

/-- Count the choices of an omitted color that leave at least two tags through M. -/
def scores (U : Finset (Finset (Fin n))) (M : Finset (Fin n)) : ℕ :=
  ((univ : Finset (Fin 5)).filter fun c =>
    1 < ((U.filter fun T => hue T ≠ c).filter fun T => M ⊆ T).card).card

private theorem scores_eq (U : Finset (Finset (Fin n))) (M : Finset (Fin n)) :
    scores U M = ((univ : Finset (Fin 5)).filter fun c =>
      1 < ((U.filter fun T => M ⊆ T).filter fun T => hue T ≠ c).card).card := by
  unfold scores
  apply congrArg Finset.card
  apply filter_congr
  intro c _
  rw [filter_filter, filter_filter]
  simp only [and_comm]

/-- Omitting either of two prescribed colors can spoil the pair, but at least
three choices preserve it. -/
theorem scores_two (hg : 2 ≤ (U.filter fun T => M ⊆ T).card) :
    3 ≤ scores U M := by
  rw [scores_eq]
  obtain ⟨A, hA, B, hB, hne⟩ := Finset.one_lt_card.mp hg
  refine le_trans (b := ({hue A, hue B}ᶜ : Finset (Fin 5)).card) ?_ (card_le_card ?_)
  · rw [card_compl, Fintype.card_fin]
    have h := card_insert_le (hue A) ({hue B} : Finset (Fin 5))
    rw [card_singleton] at h
    omega
  · intro c hc
    simp only [mem_compl, mem_insert, mem_singleton, not_or] at hc
    exact mem_filter.mpr ⟨mem_univ _, Finset.one_lt_card.mpr
      ⟨A, mem_filter.mpr ⟨hA, Ne.symm hc.1⟩, B, mem_filter.mpr ⟨hB, Ne.symm hc.2⟩, hne⟩⟩

/-- Two distinct failed choices would cover all incident tags by two singletons. -/
theorem scores_three (hg : 3 ≤ (U.filter fun T => M ⊆ T).card) :
    4 ≤ scores U M := by
  rw [scores_eq]
  let P := U.filter fun T => M ⊆ T
  let R (c : Fin 5) := P.filter fun T => hue T ≠ c
  let G := univ.filter fun c => 1 < (R c).card
  have hf : Gᶜ.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro c hc d hd
    by_contra hcd
    have cover : P ⊆ R c ∪ R d := by
      intro T hT
      apply mem_union.mpr
      by_cases h : hue T = c
      · exact Or.inr (mem_filter.mpr ⟨hT, h ▸ hcd⟩)
      · exact Or.inl (mem_filter.mpr ⟨hT, h⟩)
    have hc' : (R c).card ≤ 1 :=
      le_of_not_gt fun h => mem_compl.mp hc (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hd' : (R d).card ≤ 1 :=
      le_of_not_gt fun h => mem_compl.mp hd (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hu := (card_le_card cover).trans (card_union_le _ _)
    change 3 ≤ P.card at hg
    omega
  rw [card_compl, Fintype.card_fin] at hf
  change 4 ≤ G.card
  omega

/-- For tags differing from M by just one letter, within one color the quotient
of that letter's index by five determines the tag. -/
theorem hue_fiber (inc : ∀ T ∈ U, M ⊆ T → ∃ a, a ∉ M ∧ T = insert a M)
    (c : Fin 5) :
    ((U.filter fun T => M ⊆ T).filter fun T => hue T = c).card ≤ (n + 4) / 5 := by
  let L := (univ : Finset (Fin n)).filter fun a => a ∉ M ∧ hue (insert a M) = c
  have sub : ((U.filter fun T => M ⊆ T).filter fun T => hue T = c) ⊆
      L.image (fun a => insert a M) := by
    intro T hT
    obtain ⟨ht, hc⟩ := mem_filter.mp hT
    obtain ⟨hu, hs⟩ := mem_filter.mp ht
    obtain ⟨a, ha, rfl⟩ := inc T hu hs
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha, hc⟩, rfl⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  suffices L.card ≤ (range ((n + 4) / 5)).card by rwa [card_range] at this
  refine card_le_card_of_injOn (fun a : Fin n => a.val / 5) ?_ ?_
  · intro a _
    apply mem_range.mpr
    change a.val / 5 < (n + 4) / 5
    omega
  · intro a ha b hb he
    obtain ⟨hna, hca⟩ := (mem_filter.mp ha).2
    obtain ⟨hnb, hcb⟩ := (mem_filter.mp hb).2
    have h := congrArg Fin.val (hca.trans hcb.symm)
    change (∑ i ∈ insert a M, i.val) % 5 = (∑ i ∈ insert b M, i.val) % 5 at h
    rw [sum_insert hna, sum_insert hnb] at h
    change a.val / 5 = b.val / 5 at he
    exact Fin.ext (by omega)

/-- No color can remove more than a fifth of the alphabet, rounded up. -/
theorem scores_all (inc : ∀ T ∈ U, M ⊆ T → ∃ a, a ∉ M ∧ T = insert a M)
    (hg : (n + 4) / 5 + 2 ≤ (U.filter fun T => M ⊆ T).card) :
    scores U M = 5 := by
  rw [scores_eq]
  have ok (c : Fin 5) : 1 < ((U.filter fun T => M ⊆ T).filter fun T => hue T ≠ c).card := by
    have hf := hue_fiber inc c
    have he := card_filter_add_card_filter_not (s := U.filter fun T => M ⊆ T)
      (fun T => hue T = c)
    simp only [ne_eq]
    omega
  rw [filter_true_of_mem (fun c _ => ok c), card_univ, Fintype.card_fin]

end PrivateTags

namespace PrivateTags
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
  {A B M T V : Finset α} {i j : α} {r : ℕ}

/-- The entire lower shadow of A belongs to the class marked by j. -/
def Full (F : Finset (Finset α)) (j : α) (A : Finset α) : Prop :=
  ∀ a ∈ A, insert j (A.erase a) ∈ F ∧
    ∀ N ∈ F, A.erase a ⊆ N → N = insert j (A.erase a)

/-- The base A cannot itself be a face. -/
theorem missing (hA : A.Nonempty) (hj : j ∉ A) (full : Full F j A)
    (hM : M ∈ F) : ∃ a ∈ A, a ∉ M := by
  by_contra! h
  obtain ⟨a,ha⟩ := hA
  have sub : A ⊆ M := fun _ hx => h _ hx
  have eq := (full a ha).2 M hM ((erase_subset _ _).trans sub)
  have mem := sub ha
  rw [eq] at mem
  exact hj ((mem_insert.mp mem).resolve_right (notMem_erase _ _) ▸ ha)

/-- For every maximal word M we exhibit the deletion covering its trace
inside the tag. -/
theorem cover (hA : A.Nonempty) (hj : j ∉ A) (full : Full F j A)
    (hM : M ∈ F) :
    ∃ a ∈ A, insert j (A.erase a) ∈ F ∧
      M ∩ insert j A ⊆ insert j (A.erase a) ∧ insert j (A.erase a) ⊆ insert j A := by
  obtain ⟨a,ha,miss⟩ := missing hA hj full hM
  refine ⟨a,ha,(full a ha).1,?_,insert_subset_insert j (erase_subset _ _)⟩
  intro x hx
  obtain ⟨xm,xt⟩ := mem_inter.mp hx
  rcases mem_insert.mp xt with eq|xa
  · exact mem_insert.mpr (.inl eq)
  exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => miss (e ▸ xm),xa⟩)

/-- The full-shadow construction gives precisely the tag property of H2. -/
theorem valid (hc : A.card = r+1) (hj : j ∉ A) (full : Full F j A) :
    ∀ M ∈ F, ∃ N ∈ F, M ∩ insert j A ⊆ N ∧ N ⊆ insert j A := by
  intro M hM
  obtain ⟨a,_,hn,hx,hs⟩ := cover (card_pos.mp (by omega)) hj full hM
  exact ⟨_,hn,hx,hs⟩

/-- In an antichain, every member inside a full tag is obtained by
deleting one letter. -/
theorem incident (anti : IsAntichain (· ⊆ ·) (F : Set (Finset α)))
    (hA : A.Nonempty) (hj : j ∉ A) (full : Full F j A)
    (hM : M ∈ F) (sub : M ⊆ insert j A) :
    ∃ a ∈ A, a ∉ M ∧ insert j A = insert a M := by
  obtain ⟨a,ha,miss⟩ := missing hA hj full hM
  have eq : M = insert j (A.erase a) := by
    refine anti.eq hM (full a ha).1 ?_
    intro x hx
    rcases mem_insert.mp (sub hx) with e|xa
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => miss (e ▸ hx),xa⟩)
  refine ⟨a,ha,miss,?_⟩
  rw [eq,insert_comm a j,insert_erase ha]

/-- Distinct incident tags meet in their common member. The tags may even
come from different choices of distinguished letter. -/
theorem meet (anti : IsAntichain (· ⊆ ·) (F : Set (Finset α)))
    (hA : A.Nonempty) (hj : j ∉ A) (fa : Full F j A)
    (hB : B.Nonempty) (hi : i ∉ B) (fb : Full F i B)
    (hne : insert j A ≠ insert i B)
    (hM : M ∈ F) (hMA : M ⊆ insert j A) (hMB : M ⊆ insert i B) :
    insert j A ∩ insert i B = M := by
  obtain ⟨a,_,_,ea⟩ := incident anti hA hj fa hM hMA
  obtain ⟨b,_,_,eb⟩ := incident anti hB hi fb hM hMB
  apply Subset.antisymm _ (subset_inter hMA hMB)
  intro x hx
  rw [ea,eb] at hx
  obtain ⟨xa,xb⟩ := mem_inter.mp hx
  by_contra miss
  have ab := ((mem_insert.mp xa).resolve_right miss).symm.trans
    ((mem_insert.mp xb).resolve_right miss)
  exact hne (by rw [ea,eb,ab])

/-- For a collection of full tags, it suffices to estimate the number of
members of F covered by at least two tags, as in the sampling argument. -/
theorem incidence_bound (anti : IsAntichain (· ⊆ ·) (F : Set (Finset α)))
    (U : Finset (Finset α)) (w : ℕ)
    (tags : ∀ T ∈ U, ∃ j A, A.Nonempty ∧ j ∉ A ∧ Full F j A ∧ T = insert j A)
    (bound : F.card + U.card ≤ w +
      (F.filter fun M => 1 < (U.filter fun T => M ⊆ T).card).card) :
    (∀ T ∈ U, ∀ M ∈ F, ∃ N ∈ F, M ∩ T ⊆ N ∧ N ⊆ T) ∧
    F.card + U.card ≤ w + (F.filter fun M => ∃ T ∈ U, ∃ V ∈ U, T ∩ V = M).card := by
  constructor
  · intro T ht M hm
    obtain ⟨j,A,ha,hj,fa,rfl⟩ := tags T ht
    obtain ⟨_,_,hn,hx,hs⟩ := cover ha hj fa hm
    exact ⟨_,hn,hx,hs⟩
  apply bound.trans
  apply Nat.add_le_add_left
  apply card_le_card
  intro M hm
  obtain ⟨hM,double⟩ := mem_filter.mp hm
  obtain ⟨T,ht,V,hv,hne⟩ := one_lt_card.mp double
  obtain ⟨tU,mt⟩ := mem_filter.mp ht
  obtain ⟨vU,mv⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨hM,T,tU,V,vU,?_⟩
  obtain ⟨j,A,ha,hj,fa,rfl⟩ := tags T tU
  obtain ⟨i,B,hb,hi,fb,rfl⟩ := tags V vU
  exact meet anti ha hj fa hb hi fb hne hM mt mv

end PrivateTags

namespace PrivateTags
open Finset
variable {n : ℕ}

private lemma swap_count {α β : Type*} (A : Finset α) (B : Finset β)
    (p : α → β → Prop) [∀ i j, Decidable (p i j)] :
    (∑ i ∈ A, (B.filter fun j => p i j).card) =
      ∑ j ∈ B, (A.filter fun i => p i j).card := by
  simp only [card_filter]
  exact sum_comm

/-- Drop a single color class. If the total gain across all five choices
exceeds 5e, one of the resulting families saves at least e+1 positions. -/
theorem pick {F H U : Finset (Finset (Fin n))} {w e : ℕ}
    (anti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (sub : H ⊆ F) (size : F.card = w + e + 1)
    (tags : ∀ T ∈ U, ∃ j A, A.Nonempty ∧ j ∉ A ∧ Full F j A ∧ T = insert j A)
    (gain : 4 * U.card + 5 * e < ∑ M ∈ H, scores U M) :
    ∃ V : Finset (Finset (Fin n)),
      (∀ T ∈ V, ∀ M ∈ F, ∃ N ∈ F, M ∩ T ⊆ N ∧ N ⊆ T) ∧
      F.card + V.card ≤ w + (F.filter fun M => ∃ A ∈ V, ∃ D ∈ V, A ∩ D = M).card := by
  let V (c : Fin 5) := U.filter fun T => hue T ≠ c
  let L (c : Fin 5) := (F.filter fun M => 1 < ((V c).filter fun T => M ⊆ T).card).card
  have hits : (∑ M ∈ F, scores U M) = ∑ c, L c :=
    swap_count F univ (fun M c => 1 < ((V c).filter fun T => M ⊆ T).card)
  have cost : (∑ c, (V c).card) = U.card * 4 := by
    unfold V
    rw [swap_count univ U (fun c T => hue T ≠ c)]
    refine sum_const_nat fun T _ => ?_
    have t := card_filter_add_card_filter_not (s := (univ : Finset (Fin 5)))
      (fun c => hue T = c)
    have hh : (univ.filter fun c => hue T = c) = {hue T} := by ext; simp only [eq_comm, mem_filter, mem_univ, true_and, mem_singleton]
    rw [hh, card_singleton, card_univ, Fintype.card_fin] at t
    exact Nat.add_left_cancel (show 1 + _ = 1 + 4 from t)
  by_contra no
  have low (c : Fin 5) (_ : c ∈ univ) : L c ≤ (V c).card + e := by
    by_contra! h
    apply no
    apply Exists.intro (V c)
    refine incidence_bound anti _ _ (fun T ht => tags T (mem_filter.mp ht).1) ?_
    change F.card + (V c).card ≤ w + L c
    omega
  have all := sum_le_sum low
  rw [sum_add_distrib, cost, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at all
  have b := gain.trans_le (sum_le_sum_of_subset sub)
  rw [hits] at b
  omega

end PrivateTags

namespace PrivateTags
open Finset
variable {n r s : ℕ} {F B H : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}
  {j : Fin n} {T M : Finset (Fin n)}

/-- The class supplies one tag for each complete upper shadow. -/
def pool (j : Fin n) (r : ℕ) (H : Finset (Finset (Fin n))) :=
  univ.filter fun T : Finset (Fin n) => j ∈ T ∧ T.card = r+2 ∧ ∀ x ∈ T.erase j, T.erase x ∈ H

lemma marked_sub (h : labelsOk F B lab) : marked B lab j r ⊆ layers j r := by
  intro M hm
  obtain ⟨mb,eq,hc⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨mem_univ _,eq ▸ (h.2 M mb).1,hc⟩

lemma pool_complete (h : labelsOk F B lab)
    (ht : T ∈ pool j r (marked B lab j r)) :
    ∃ i A, A.Nonempty ∧ i ∉ A ∧ Full F i A ∧ T = insert i A := by
  obtain ⟨hj,hc,rest⟩ := (mem_filter.mp ht).2
  refine ⟨j,T.erase j,card_pos.mp (by rw [card_erase_of_mem hj,hc]; omega),
    notMem_erase _ _,?_,(insert_erase hj).symm⟩
  intro x hx
  obtain ⟨m,eq,_⟩ := mem_filter.mp (rest x hx)
  obtain ⟨inT,uniq⟩ := h.2 _ m
  rw [eq] at inT uniq
  rw [erase_right_comm, insert_erase inT]
  exact ⟨h.1 m,uniq⟩

private lemma pool_size (j : Fin n) (r : ℕ) (H : Finset (Finset (Fin n))) :
    (r+1) * (pool j r H).card ≤
      ∑ M ∈ H, ((pool j r H).filter fun T => M ⊆ T).card := by
  rw [swap_count H _ (fun M T => M ⊆ T), mul_comm]
  have unit : ∑ _T ∈ pool j r H, (r+1) = (pool j r H).card * (r+1) := sum_const_nat (fun _ _ => rfl)
  rw [← unit]
  refine sum_le_sum fun T ht => ?_
  obtain ⟨hj,hc,rest⟩ := (mem_filter.mp ht).2
  have eq : r+1 = (T.erase j).card := by rw [card_erase_of_mem hj,hc]; omega
  rw [eq]
  refine card_le_card_of_injOn (fun a => T.erase a)
    (fun a ha => mem_filter.mpr ⟨rest a ha,erase_subset _ _⟩) ?_
  intro a ha b hb he
  by_contra diff
  have h : b ∈ T.erase a := mem_erase.mpr ⟨Ne.symm diff,(mem_erase.mp hb).2⟩
  change T.erase a = T.erase b at he
  rw [he] at h
  exact notMem_erase b T h

private lemma cover_cost (A : Finset (Finset (Fin n))) (M : Finset (Fin n))
    (h : ∀ T ∈ A, (T \ M).card = 1) :
    (A.biUnion (fun T => T \ M)).card ≤ A.card := by
  exact card_biUnion_le.trans (le_of_eq ((sum_const_nat h).trans (mul_one _)))

set_option maxHeartbeats 600000 in
private lemma one_step (sub : H ⊆ layers j r) (hs : n = r+s+1) (hm : M ∈ H) :
    s ≤ ((pool j r H).filter fun T => M ⊆ T).card +
      (((layers j r \ H).filter fun N => (M \ N).card = 1)).card := by
  obtain ⟨hj,hc⟩ := (mem_filter.mp (sub hm)).2
  let A := (pool j r H).filter fun T => M ⊆ T
  let C := (layers j r \ H).filter fun N => (M \ N).card = 1
  have good : ∀ T ∈ A, (T \ M).card = 1 := by
    intro T ht
    obtain ⟨hp,st⟩ := mem_filter.mp ht
    rw [card_sdiff_of_subset st,(mem_filter.mp hp).2.2.1,hc]
    omega
  have bad : ∀ T ∈ C, (T \ M).card = 1 := by
    intro T ht
    obtain ⟨hp,st⟩ := mem_filter.mp ht
    have e := (mem_filter.mp (mem_sdiff.mp hp).1).2.2
    exact (card_sdiff_comm (e.trans hc.symm)).trans st
  have cov : Mᶜ ⊆ A.biUnion (fun T => T \ M) ∪ C.biUnion (fun T => T \ M) := by
    intro b hb
    have bm := mem_compl.mp hb
    have bt := mem_insert_self b M
    have jt : j ∈ insert b M := mem_insert_of_mem hj
    have ct : (insert b M).card = r+2 := by rw [card_insert_of_notMem bm,hc]
    by_cases ok : ∀ x ∈ (insert b M).erase j, (insert b M).erase x ∈ H
    · exact mem_union_left _ (mem_biUnion.mpr ⟨insert b M,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,jt,ct,ok⟩,subset_insert _ _⟩,
        mem_sdiff.mpr ⟨bt,bm⟩⟩)
    by_cases hx : ∃ x ∈ (insert b M).erase j, (insert b M).erase x ∉ H
    case neg => exact (ok (fun x hx1 => by by_contra h; exact hx ⟨x,hx1,h⟩)).elim
    obtain ⟨x,hx,out⟩ := hx
    obtain ⟨xj,xt⟩ := mem_erase.mp hx
    have xb : x ≠ b := by rintro rfl; rw [erase_insert bm] at out; exact out hm
    have xm := (mem_insert.mp xt).resolve_left xb
    let N := (insert b M).erase x
    have hN : N ∈ layers j r := mem_filter.mpr ⟨mem_univ _,
      mem_erase.mpr ⟨Ne.symm xj,jt⟩,by dsimp only [N]; rw [card_erase_of_mem xt,ct]; omega⟩
    have eq : M \ N = {x} := by
      ext z
      simp only [N,mem_sdiff,mem_erase,mem_insert,mem_singleton]
      by_cases ze : z = x
      · simp only [ze, xm, ne_eq, not_true_eq_false, or_true, and_true, not_false_eq_true, and_self]
      · simp only [ne_eq, ze, not_false_eq_true, true_and, not_or, iff_false, not_and, Decidable.not_not]; exact fun h _ => h
    exact mem_union_right _ (mem_biUnion.mpr ⟨N,
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨hN,out⟩,by rw [eq,card_singleton]⟩,
      mem_sdiff.mpr ⟨mem_erase.mpr ⟨Ne.symm xb,bt⟩,bm⟩⟩)
  have size := (card_le_card cov).trans (card_union_le _ _)
  rw [card_compl,Fintype.card_fin,hc,show n - (r+1) = s by omega] at size
  exact size.trans (Nat.add_le_add (cover_cost _ _ good) (cover_cost _ _ bad))

end PrivateTags

namespace PrivateTags
open Finset
variable {n r s : ℕ} {F B H : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}
  {j : Fin n} {T M : Finset (Fin n)}

private lemma all_steps (sub : H ⊆ layers j r) (hs : n = r+s+1) :
    H.card * s ≤
      (∑ M ∈ H, ((pool j r H).filter fun T => M ⊆ T).card) +
        (outgoing j r H).card := by
  have b := sum_le_sum (s := H) (fun _ hm => one_step sub hs hm)
  rw [sum_const_nat (m := s) (fun _ _ => rfl), sum_add_distrib] at b
  rw [outgoing, card_filter, sum_product]
  simpa only [card_filter] using b

set_option maxHeartbeats 600000 in
private lemma one_score (hs : n = r+s+1) (close : r ≤ s+1)
    (lo : 4 ≤ s) (hm : M ∈ layers j r) :
    5 * ((pool j r H).filter fun T => M ⊆ T).card ≤
    (s - 1) * scores (pool j r H) M + 5 := by
  let U := pool j r H
  let A := U.filter fun T => M ⊆ T
  have inc : ∀ T ∈ U, M ⊆ T → ∃ a, a ∉ M ∧ T = insert a M := by
    intro T ht sub
    have hc := (mem_filter.mp hm).2.2
    have ht' := (mem_filter.mp ht).2.2.1
    have d : (T \ M).card = 1 := by rw [card_sdiff_of_subset sub]; omega
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (T \ M).card)
    obtain ⟨ta,na⟩ := mem_sdiff.mp ha
    exact ⟨a,na,(eq_of_subset_of_card_le (insert_subset ta sub)
      (by rw [card_insert_of_notMem na]; omega)).symm⟩
  have size : A.card ≤ s := by
    have cover : A.card ≤ Mᶜ.card := by
      have ex : ∀ T ∈ A, ∃ a, a ∉ M ∧ T = insert a M :=
        fun T ht => inc T (mem_filter.mp ht).1 (mem_filter.mp ht).2
      have ex' : ∀ T : A, ∃ a, a ∉ M ∧ T.val = insert a M :=
        fun T => ex T T.property
      let f (T : A) := Classical.choose (ex' T)
      have good (T : A) : f T ∉ M ∧ T.val = insert (f T) M := Classical.choose_spec (ex' T)
      let g : A → ↥(Mᶜ) := fun T => ⟨f T,mem_compl.mpr (good T).1⟩
      have inj : Function.Injective g := by
        intro x y he
        have hxy : f x = f y := congrArg Subtype.val he
        exact Subtype.ext ((good x).2.trans (by rw [hxy,← (good y).2]))
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj
    rw [card_compl,Fintype.card_fin,(mem_filter.mp hm).2.2] at cover
    omega
  change 5 * A.card ≤ (s-1) * scores U M + 5
  by_cases many : (n+4)/5+2 ≤ A.card
  · rw [scores_all inc many]
    omega
  by_cases three : 3 ≤ A.card
  · have hq := Nat.mul_le_mul_left (s-1) (scores_three (U := U) (M := M) three)
    have upper : n + 4 ≤ 2*s+6 := by omega
    have val : 5*A.card ≤ 4*(s-1)+5 := by
      by_cases sh : s ≤ 4 <;> omega
    omega
  by_cases two : 2 ≤ A.card
  · have hq := Nat.mul_le_mul_left (s-1) (scores_two (U := U) (M := M) two)
    omega
  omega

end PrivateTags

namespace PrivateTags
open Finset
variable {n r s : ℕ} {F B H : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}
  {j : Fin n}

set_option maxHeartbeats 600000 in
private lemma gain_arith (R s e a u g q d : ℕ) (hs : 4 ≤ s) (hr : s ≤ R)
    (uBound : R*u ≤ g) (gBound : a*s ≤ g+d)
    (qBound : 5*g ≤ (s-1)*q + a*5)
    (saving : 5*R*(s-1)*e + (5*R-4*s+4)*d < (5*R-4*s)*(s-1)*a) :
    4*u + 5*e < q := by
  by_contra! h
  have pq := qBound.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)
  have cq := Nat.mul_le_mul_left R pq
  have cu := Nat.mul_le_mul_left (4*(s-1)) uBound
  have cg := Nat.mul_le_mul_left (5*R-4*s+4) gBound
  have c1 : 5*R-4*s+4*(s-1)+4 = 5*R := by omega
  have c2 : (5*R-4*s+4)*s = (5*R-4*s)*(s-1) + 5*R := by
    have e1 : 5*R-4*s + 4*s = 5*R := by omega
    have e2 : s-1+1 = s := by omega
    linarith only [e1,congrArg (fun x => (5*R-4*s)*x) e2]
  linarith only [saving,cq,cu,cg,congrArg (fun x => x*g) c1,congrArg (fun x => x*a) c2]

/-- A large class with small swap boundary admits a selection saving e+1. -/
theorem compress_class (anti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (j : Fin n) (r s w e : ℕ)
    (dim : n = r+s+1) (close : r ≤ s+1) (close' : s ≤ r+1) (lo : 4 ≤ s)
    (size : F.card = w + e + 1)
    (saving : 5*(r+1)*(s-1)*e +
        (5*(r+1)-4*s+4)*(outgoing j r (marked B lab j r)).card <
        (5*(r+1)-4*s)*(s-1)*(marked B lab j r).card) :
    ∃ V : Finset (Finset (Fin n)),
      (∀ T ∈ V, ∀ M ∈ F, ∃ N ∈ F, M ∩ T ⊆ N ∧ N ⊆ T) ∧
      F.card + V.card ≤ w + (F.filter fun M => ∃ A ∈ V, ∃ D ∈ V, A ∩ D = M).card := by
  let H := marked B lab j r
  let U := pool j r H
  have sub : H ⊆ layers j r := marked_sub ok
  have inF : H ⊆ F := (filter_subset _ _).trans ok.1
  refine pick (U := U) anti inF size (fun _ ht => pool_complete ok ht) ?_
  refine gain_arith (r+1) s e H.card U.card _ _ _ lo close'
    (pool_size j r H) (all_steps sub dim) ?_ saving
  have t := sum_le_sum (s := H) (fun M hm => one_score (H := H) dim close lo (sub hm))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const_nat (m := 5) (fun _ _ => rfl)] at t
  exact t

end PrivateTags

/-!
The directed edge boundary in the Johnson graph. Average the directed cut
metric over relabelings. Each edge has the same average cost, and a shortest
path between two vertices uses one swap per element of their difference.
-/

namespace PrivateTags
open Finset
variable {α : Type*} [DecidableEq α]

/-- An ordered pair crosses out of H by a single swap. -/
def swapsOut (X H : Finset (Finset α)) : Finset (Finset α × Finset α) :=
  (H ×ˢ (X \ H)).filter fun e => (e.1 \ e.2).card = 1

namespace Johnson

private def flip (A : Finset α) (x y : α) := insert y (A.erase x)

private lemma flip_facts {A : Finset α} {x y : α} (hx : x ∈ A) (hy : y ∉ A) :
    (flip A x y).card = A.card ∧ A \ flip A x y = {x} ∧ flip A x y \ A = {y} := by
  have ne : x ≠ y := by rintro rfl; exact hy hx
  refine ⟨?_,?_,?_⟩
  · have h : y ∉ A.erase x := fun hy' => hy (mem_erase.mp hy').2
    have := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
    rw [flip,card_insert_of_notMem h,card_erase_of_mem hx]
    omega
  · ext z
    by_cases h : z = x
    · simp only [flip, h, mem_sdiff, hx, mem_insert, ne, mem_erase, ne_eq, not_true_eq_false,
        and_true, or_self, not_false_eq_true, and_self, mem_singleton]
    simp only [flip, mem_sdiff, mem_insert, mem_erase, ne_eq, h, not_false_eq_true,
        true_and, not_or, mem_singleton, iff_false, not_and, Decidable.not_not]
    exact fun h _ => h
  · ext z
    by_cases h : z = y
    · simp only [flip, h, mem_sdiff, mem_insert, mem_erase, ne_eq, hy, and_false,
        or_false, not_false_eq_true, and_self, mem_singleton]
    simp only [flip, mem_sdiff, mem_insert, h, mem_erase, ne_eq, false_or,
        mem_singleton, iff_false, not_and, Decidable.not_not, and_imp, imp_self, implies_true]

omit [DecidableEq α] in
private lemma map_trans (A : Finset α) (σ τ : Equiv.Perm α) :
    A.map (σ.trans τ).toEmbedding = (A.map σ.toEmbedding).map τ.toEmbedding := by
  rw [map_map]
  rfl

private lemma swap_outside {A : Finset α} {x y : α} (hx : x ∉ A) (hy : y ∉ A) :
    A.map (Equiv.swap x y).toEmbedding = A := by
  apply eq_of_subset_of_card_le _ (by simp only [card_map, Std.le_refl])
  intro z hz
  obtain ⟨t,ht,rfl⟩ := mem_map.mp hz
  have tx : t ≠ x := fun e => hx (e ▸ ht)
  have ty : t ≠ y := fun e => hy (e ▸ ht)
  simpa only [Function.Embedding.coeFn_mk, Equiv.swap_apply_of_ne_of_ne tx ty] using ht

omit [DecidableEq α] in
private lemma mapped_outside {A B : Finset α} {x : α} (σ : Equiv.Perm α)
    (h : A.map σ.toEmbedding = B) (hx : x ∉ A) : σ x ∉ B := by
  rw [← h]
  intro hin
  obtain ⟨y,hy,eq⟩ := mem_map.mp hin
  exact hx (σ.injective eq ▸ hy)

private lemma align {A B : Finset α} (hc : A.card = B.card)
    {x y z t : α} (hx : x ∉ A) (hy : y ∉ A) (hz : z ∉ B) (ht : t ∉ B)
    (xy : x ≠ y) (zt : z ≠ t) :
    ∃ σ : Equiv.Perm α, A.map σ.toEmbedding = B ∧ σ x = z ∧ σ y = t := by
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_map_finset_eq A B hc
  let τ := π.trans (Equiv.swap (π x) z)
  have hτ : A.map τ.toEmbedding = B := by
    rw [map_trans,hπ,swap_outside (mapped_outside π hπ hx) hz]
  have tx : τ x = z := Equiv.swap_apply_left _ _
  have nz : z ≠ τ y := tx ▸ τ.injective.ne xy
  refine ⟨τ.trans (Equiv.swap (τ y) t),?_,?_,Equiv.swap_apply_left _ _⟩
  · rw [map_trans,hτ,swap_outside (mapped_outside τ hτ hy) ht]
  · rw [Equiv.trans_apply,tx,Equiv.swap_apply_of_ne_of_ne nz zt]

private lemma structure_edge {A B : Finset α} (hc : A.card = B.card)
    (adj : (A \ B).card = 1) :
    ∃ x y, x ∉ A ∩ B ∧ y ∉ A ∩ B ∧ x ≠ y ∧
      insert x (A ∩ B) = A ∧ insert y (A ∩ B) = B := by
  obtain ⟨x,hx⟩ := card_eq_one.mp adj
  obtain ⟨y,hy⟩ := card_eq_one.mp ((card_sdiff_comm hc).symm.trans adj)
  have ⟨xa,xb⟩ := mem_sdiff.mp (show x ∈ A \ B by rw [hx]; simp only [mem_singleton])
  have ⟨yb,ya⟩ := mem_sdiff.mp (show y ∈ B \ A by rw [hy]; simp only [mem_singleton])
  refine ⟨x,y,fun h => xb (mem_inter.mp h).2,fun h => ya (mem_inter.mp h).1,
    fun e => ya (e ▸ xa),?_,?_⟩
  · apply Subset.antisymm (insert_subset xa inter_subset_left) _
    intro a ha
    by_cases ab : a ∈ B
    · exact mem_insert_of_mem (mem_inter.mpr ⟨ha,ab⟩)
    have h : a ∈ A \ B := mem_sdiff.mpr ⟨ha,ab⟩
    rw [hx] at h
    exact mem_insert.mpr (.inl (mem_singleton.mp h))
  · apply Subset.antisymm (insert_subset yb inter_subset_right) _
    intro a ha
    by_cases ab : a ∈ A
    · exact mem_insert_of_mem (mem_inter.mpr ⟨ab,ha⟩)
    have h : a ∈ B \ A := mem_sdiff.mpr ⟨ha,ab⟩
    rw [hy] at h
    exact mem_insert.mpr (.inl (mem_singleton.mp h))

set_option maxHeartbeats 600000 in
private lemma edge_transitive {A B C D : Finset α} {r : ℕ}
    (ha : A.card = r) (hb : B.card = r) (hc : C.card = r) (hd : D.card = r)
    (hab : (A \ B).card = 1) (hcd : (C \ D).card = 1) :
    ∃ σ : Equiv.Perm α, A.map σ.toEmbedding = C ∧ B.map σ.toEmbedding = D := by
  obtain ⟨x,y,hx,hy,xy,ax,by'⟩ := structure_edge (ha.trans hb.symm) hab
  obtain ⟨z,t,hz,ht,zt,cz,dt⟩ := structure_edge (hc.trans hd.symm) hcd
  have same : (A ∩ B).card = (C ∩ D).card := by
    have := card_sdiff_add_card_inter A B
    have := card_sdiff_add_card_inter C D
    omega
  obtain ⟨σ,hσ,sx,sy⟩ := align same hx hy hz ht xy zt
  refine ⟨σ,?_,?_⟩
  · rw [← ax, map_insert, hσ]
    exact (congrArg (fun u => insert u (C ∩ D)) sx).trans cz
  · rw [← by', map_insert, hσ]
    exact (congrArg (fun u => insert u (C ∩ D)) sy).trans dt

variable [Fintype α]

private def cost (H : Finset (Finset α)) (A B : Finset α) : ℕ :=
  if A ∈ H ∧ B ∉ H then 1 else 0

private def avg (H : Finset (Finset α)) (A B : Finset α) : ℕ :=
  ∑ σ : Equiv.Perm α, cost H (A.map σ.toEmbedding) (B.map σ.toEmbedding)

private lemma triangle (H : Finset (Finset α)) (A B C : Finset α) :
    avg H A C ≤ avg H A B + avg H B C := by
  unfold avg
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro σ _
  unfold cost
  by_cases h : B.map σ.toEmbedding ∈ H
  · simp only [h, not_true_eq_false, and_false, ↓reduceIte, true_and, ite_not, zero_add]
    split <;> simp_all
  · simp only [h, not_false_eq_true, and_true, false_and, ↓reduceIte, add_zero]
    split <;> simp_all

private lemma symmetric (H : Finset (Finset α)) (A B : Finset α) (σ : Equiv.Perm α) :
    avg H (A.map σ.toEmbedding) (B.map σ.toEmbedding) = avg H A B := by
  let e : Equiv.Perm α ≃ Equiv.Perm α :=
    ⟨fun τ => σ.trans τ, fun τ => σ.symm.trans τ,
     fun τ => by ext; simp only [Equiv.trans_apply, Equiv.apply_symm_apply], fun τ => by ext; simp only [Equiv.trans_apply, Equiv.symm_apply_apply]⟩
  apply Fintype.sum_equiv e
  intro τ
  change _ = cost H (A.map (σ.trans τ).toEmbedding) (B.map (σ.trans τ).toEmbedding)
  rw [map_trans,map_trans]

private lemma shortest (H : Finset (Finset α)) {r L : ℕ}
    (unit : ∀ A B : Finset α, A.card = r → B.card = r → (A \ B).card = 1 →
      avg H A B = L) (A B : Finset α) (ha : A.card = r) (hb : B.card = r) :
    avg H A B ≤ (A \ B).card * L := by
  generalize he : (A \ B).card = n
  induction n generalizing A with
  | zero =>
    have sub : A ⊆ B := by
      by_contra h
      exact (card_pos.mpr (sdiff_nonempty.mpr h)).ne' he
    have e := eq_of_subset_of_card_le sub (ha.trans hb.symm).symm.le
    simp only [avg, cost, e, and_not_self, ↓reduceIte, sum_const_zero, zero_mul, Std.le_refl]
  | succ n ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (A \ B).card)
    have rev := card_sdiff_comm (ha.trans hb.symm)
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (B \ A).card)
    have ⟨xa,xb⟩ := mem_sdiff.mp hx
    have ⟨yb,ya⟩ := mem_sdiff.mp hy
    obtain ⟨hc,ac,_⟩ := flip_facts xa ya
    have adj := unit A (flip A x y) ha (hc.trans ha) (by rw [ac,card_singleton])
    have rest : flip A x y \ B = (A \ B).erase x := by
      ext z
      by_cases e : z = y
      · simp only [e, mem_sdiff, yb, not_true_eq_false, and_false, mem_erase, ne_eq]
      simp only [flip, mem_sdiff, mem_insert, e, mem_erase, ne_eq, false_or, and_assoc]
    have bound := ih (flip A x y) (hc.trans ha)
      (by rw [rest,card_erase_of_mem hx,he,Nat.add_sub_cancel])
    apply (triangle H A (flip A x y) B).trans
    rw [adj,Nat.succ_mul,Nat.add_comm (n*L)]
    exact Nat.add_le_add_left bound _

private def renamePair (σ : Equiv.Perm α) (p : Finset α × Finset α) :=
  (p.1.map σ.toEmbedding,p.2.map σ.toEmbedding)

omit [Fintype α] [DecidableEq α] in
private lemma unrename (σ : Equiv.Perm α) (p : Finset α × Finset α) :
    renamePair σ.symm (renamePair σ p) = p := by
  rcases p with ⟨A,B⟩
  simp only [renamePair, ← map_trans, Equiv.self_trans_symm, Equiv.refl_toEmbedding, map_refl]

private lemma average_sum (H : Finset (Finset α)) (T : Finset (Finset α × Finset α))
    (stable : ∀ σ : Equiv.Perm α, ∀ e ∈ T, renamePair σ e ∈ T) :
    (∑ e ∈ T, avg H e.1 e.2) = Fintype.card (Equiv.Perm α) *
      (T.filter fun e => e.1 ∈ H ∧ e.2 ∉ H).card := by
  unfold avg
  rw [sum_comm,← card_univ]
  apply sum_const_nat
  intro σ _
  rw [card_filter]
  refine sum_bij' (fun p _ => renamePair σ p) (fun p _ => renamePair σ.symm p)
    (stable σ) (stable σ.symm) (fun p _ => unrename σ p) ?_ (fun _ _ => rfl)
  intro p _
  exact unrename σ.symm p

set_option maxHeartbeats 600000 in
private lemma all_distance {m r : ℕ} (hm : Fintype.card α = m) (hm0 : 0 < m)
    (X : Finset (Finset α)) (hX : ∀ A, A ∈ X ↔ A.card = r)
    (hw : X.card = m.choose r) :
    m * (∑ e ∈ X ×ˢ X, (e.1 \ e.2).card) =
      X.card * (r * (X.card * (m-r))) := by
  have avoid (x : α) : m * (X.filter fun B => x ∉ B).card = X.card * (m - r) := by
    have e : (X.filter fun B => x ∉ B) = powersetCard r (univ.erase x) := by
      ext B
      rw [mem_filter,hX,mem_powersetCard]
      constructor
      · rintro ⟨hb,hx⟩
        exact ⟨fun y hy => mem_erase.mpr ⟨fun eq => hx (eq ▸ hy),mem_univ _⟩,hb⟩
      · rintro ⟨sub,hb⟩
        exact ⟨hb,fun hx => notMem_erase x univ (sub hx)⟩
    rw [e,card_powersetCard,card_erase_of_mem (mem_univ x),card_univ,hm,hw,mul_comm]
    have h := Nat.choose_mul_succ_eq (m-1) r
    rwa [Nat.sub_add_cancel hm0] at h
  rw [sum_product,mul_sum]
  apply sum_const_nat
  intro A hA
  dsimp only
  simp_rw [sdiff_eq_filter,card_filter]
  rw [sum_comm,mul_sum]
  have h := sum_const_nat (s := A) (m := X.card * (m-r))
    (f := fun x => m * (X.filter fun B => x ∉ B).card) (fun x _ => avoid x)
  simpa only [card_filter,(hX A).mp hA] using h

private def edges (X : Finset (Finset α)) :=
  (X ×ˢ X).filter fun e => (e.1 \ e.2).card = 1

private lemma enough_edges {m r : ℕ} (hm : Fintype.card α = m)
    (X : Finset (Finset α)) (hX : ∀ A, A ∈ X ↔ A.card = r) :
    X.card * (r * (m-r)) ≤ (edges X).card := by
  rw [edges,card_filter,sum_product,← sum_const_nat (s := X) (f := fun _ => r * (m-r))
    (m := r * (m-r)) (fun _ _ => rfl)]
  apply sum_le_sum
  intro A hA
  dsimp only
  rw [← card_filter]
  have ha := (hX A).mp hA
  have size : (A ×ˢ Aᶜ).card = r * (m-r) := by rw [card_product,card_compl,hm,ha]
  rw [← size]
  apply card_le_card_of_injOn (fun p : α × α => flip A p.1 p.2)
  · intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hc,he,_⟩ := flip_facts hx (mem_compl.mp hy)
    exact mem_filter.mpr ⟨(hX _).mpr (hc.trans ha),by rw [he,card_singleton]⟩
  intro p hp q hq eq
  obtain ⟨px,py⟩ := mem_product.mp hp
  obtain ⟨qx,qy⟩ := mem_product.mp hq
  obtain ⟨_,pa,pb⟩ := flip_facts px (mem_compl.mp py)
  obtain ⟨_,qa,qb⟩ := flip_facts qx (mem_compl.mp qy)
  change flip A p.1 p.2 = flip A q.1 q.2 at eq
  rw [eq,qa] at pa
  rw [eq,qb] at pb
  exact Prod.ext (singleton_inj.mp pa.symm) (singleton_inj.mp pb.symm)

omit [Fintype α] in
private lemma crossing_all (X H : Finset (Finset α)) (hh : H ⊆ X) :
    ((X ×ˢ X).filter fun e => e.1 ∈ H ∧ e.2 ∉ H) = H ×ˢ (X \ H) := by
  ext e
  simp only [mem_filter,mem_product,mem_sdiff]
  exact ⟨fun h => ⟨h.2.1,h.1.2,h.2.2⟩,fun h => ⟨⟨hh h.1,h.2.1⟩,h.1,h.2.2⟩⟩

omit [Fintype α] in
private lemma crossing_edges (X H : Finset (Finset α)) (hh : H ⊆ X) :
    ((edges X).filter fun e => e.1 ∈ H ∧ e.2 ∉ H) = swapsOut X H := by
  rw [swapsOut,← crossing_all X H hh]
  ext e
  simp only [edges,mem_filter]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

end Johnson
open Johnson

/-- The Johnson graph on r-subsets of an m-element type has directed
boundary at least m times the normalized product of the two part sizes. -/
theorem johnson_bound [Fintype α] {m r : ℕ} (hm : Fintype.card α = m)
    (hr : 0 < r) (hrm : r < m) (H : Finset (Finset α))
    (hh : H ⊆ powersetCard r (univ : Finset α)) :
    m * H.card * (m.choose r - H.card) ≤
      m.choose r * (swapsOut (powersetCard r univ) H).card := by
  let X := powersetCard r (univ : Finset α)
  let P := Fintype.card (Equiv.Perm α)
  have hw : X.card = m.choose r := by rw [show X = powersetCard r univ from rfl,
    card_powersetCard,card_univ,hm]
  have hX (A : Finset α) : A ∈ X ↔ A.card = r := mem_powersetCard_univ
  have large := enough_edges hm X hX
  have positive : 0 < X.card * (r * (m-r)) := by
    rw [hw]
    exact Nat.mul_pos (Nat.choose_pos hrm.le) (Nat.mul_pos hr (Nat.sub_pos_of_lt hrm))
  obtain ⟨p,hp⟩ := card_pos.mp (lt_of_lt_of_le positive large)
  obtain ⟨hab,adj⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  let L := avg H p.1 p.2
  have unit (A B : Finset α) (hA : A.card = r) (hB : B.card = r)
      (edge : (A \ B).card = 1) : avg H A B = L := by
    obtain ⟨σ,eA,eB⟩ := edge_transitive hA hB ((hX _).mp ha) ((hX _).mp hb) edge adj
    rw [← symmetric H A B σ,eA,eB]
  have stable (σ : Equiv.Perm α) (e) (he : e ∈ X ×ˢ X) : renamePair σ e ∈ X ×ˢ X := by
    simpa only [renamePair,mem_product,hX,card_map] using he
  have allpairs : (∑ e ∈ X ×ˢ X, avg H e.1 e.2) = P * (H.card * (X.card - H.card)) := by
    rw [average_sum H _ stable,crossing_all X H hh,card_product,card_sdiff_of_subset hh]
  have bound : (∑ e ∈ X ×ˢ X, avg H e.1 e.2) ≤ (∑ e ∈ X ×ˢ X, (e.1 \ e.2).card) * L := by
    rw [sum_mul]
    apply sum_le_sum
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_product.mp he
    exact shortest H unit _ _ ((hX _).mp h₁) ((hX _).mp h₂)
  have stable_edges (σ : Equiv.Perm α) (e) (he : e ∈ edges X) : renamePair σ e ∈ edges X := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨stable σ e h₁,?_⟩
    simp only [renamePair,← Finset.map_sdiff,card_map,h₂]
  have incident : (edges X).card * L = P * (swapsOut X H).card := by
    have unit' : ∀ e ∈ edges X, avg H e.1 e.2 = L := by
      intro e he
      obtain ⟨h₁,h₂⟩ := mem_filter.mp he
      obtain ⟨h₃,h₄⟩ := mem_product.mp h₁
      exact unit _ _ ((hX _).mp h₃) ((hX _).mp h₄) h₂
    rw [← sum_const_nat unit',average_sum H _ stable_edges,crossing_edges X H hh]
  rw [← hw]
  apply Nat.le_of_mul_le_mul_left (c := P) _ (show 0 < P from Fintype.card_pos)
  calc
    P * (m * H.card * (X.card - H.card))
        = m * (P * (H.card * (X.card - H.card))) := by ring
    _ = m * ∑ e ∈ X ×ˢ X, avg H e.1 e.2 := by rw [allpairs]
    _ ≤ m * ((∑ e ∈ X ×ˢ X, (e.1 \ e.2).card) * L) := Nat.mul_le_mul_left m bound
    _ = X.card * (X.card * (r * (m-r)) * L) := by
      rw [← mul_assoc,all_distance hm (by omega) X hX hw]
      ring
    _ ≤ X.card * ((edges X).card * L) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L large)
    _ = P * (X.card * (swapsOut X H).card) := by rw [incident]; ring

end PrivateTags

namespace PrivateTags
open Finset
variable {n : ℕ}

/-- Remove the common marked letter and apply the Johnson graph expansion
on the remaining alphabet. Adding the letter back preserves every swap. -/
theorem layer_bound (j : Fin n) (r : ℕ) (hr : 0 < r) (hrn : r < n - 1)
    (H : Finset (Finset (Fin n))) (sub : H ⊆ layers j r) :
    (n-1) * H.card * ((n-1).choose r - H.card) ≤
      (n-1).choose r * (outgoing j r H).card ∧ H.card ≤ (n-1).choose r := by
  let Y := (univ : Finset (Fin n)).erase j
  let e : (↥Y) ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  let withLetter (A : Finset (↥Y)) := insert j (A.map e)
  let X := powersetCard r (univ : Finset (↥Y))
  have cardY : Fintype.card (↥Y) = n - 1 := by
    rw [Fintype.card_coe,show Y = univ.erase j from rfl,card_erase_of_mem (mem_univ j),
      card_univ,Fintype.card_fin]
  have noJ (A : Finset (↥Y)) : j ∉ A.map e := by
    intro h
    obtain ⟨a,_,eq⟩ := mem_map.mp h
    exact (mem_erase.mp a.2).1 eq
  have inj : Function.Injective withLetter := by
    intro A B eq
    have h := congrArg (fun S : Finset (Fin n) => S.erase j) eq
    simp only [withLetter,erase_insert (noJ _)] at h
    exact map_injective e h
  have size (A : Finset (↥Y)) : (withLetter A).card = A.card + 1 := by
    rw [show withLetter A = insert j (A.map e) from rfl,card_insert_of_notMem (noJ A),card_map]
  have land {A} (h : A ∈ X) : withLetter A ∈ layers j r := by
    refine mem_filter.mpr ⟨mem_univ _,mem_insert_self _ _,?_⟩
    rw [size,mem_powersetCard_univ.mp h]
  have cover {M} (hM : M ∈ layers j r) : ∃ A ∈ X, withLetter A = M := by
    obtain ⟨_,hj,hcard⟩ := mem_filter.mp hM
    let A := univ.filter fun x : ↥Y => e x ∈ M
    have eq : withLetter A = M := by
      ext x
      constructor
      · intro hx
        rcases mem_insert.mp hx with eq | ha
        · exact eq.symm ▸ hj
        obtain ⟨y,hy,rfl⟩ := mem_map.mp ha
        exact (mem_filter.mp hy).2
      · intro hx
        by_cases eq : x = j
        · exact mem_insert.mpr (.inl eq)
        let y : ↥Y := ⟨x,mem_erase.mpr ⟨eq,mem_univ _⟩⟩
        exact mem_insert_of_mem (mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ y,hx⟩,rfl⟩)
    have h := size A
    rw [eq,hcard] at h
    exact ⟨A,mem_powersetCard_univ.mpr (by omega),eq⟩
  let G := X.filter fun A => withLetter A ∈ H
  have gsub : G ⊆ X := filter_subset _ _
  have gcard : G.card = H.card := by
    have eq : G.image withLetter = H := by
      ext M
      constructor
      · intro hn
        obtain ⟨A,ha,rfl⟩ := mem_image.mp hn
        exact (mem_filter.mp ha).2
      · intro hm
        obtain ⟨A,ha,rfl⟩ := cover (sub hm)
        exact mem_image.mpr ⟨A,mem_filter.mpr ⟨ha,hm⟩,rfl⟩
    rw [← eq,card_image_of_injective _ inj]
  have same (A B : Finset (↥Y)) :
      (withLetter A \ withLetter B).card = (A \ B).card := by
    have eq : withLetter A \ withLetter B = (A \ B).map e := by
      rw [Finset.map_sdiff]
      ext x
      by_cases h : x = j
      · simp only [insert_sdiff_insert, h, mem_sdiff, noJ, mem_insert, or_false,
          not_true_eq_false, and_self, not_false_eq_true, and_true, withLetter]
      simp only [insert_sdiff_insert, mem_sdiff, mem_map, Subtype.exists, mem_insert,
          h, false_or, not_exists, not_and, withLetter]
    rw [eq,card_map]
  have edges : (swapsOut X G).card ≤ (outgoing j r H).card := by
    apply card_le_card_of_injOn (fun p : Finset (↥Y) × Finset (↥Y) => (withLetter p.1,withLetter p.2))
    · intro p hp
      obtain ⟨hm,adj⟩ := mem_filter.mp hp
      obtain ⟨hA,hB⟩ := mem_product.mp hm
      obtain ⟨hBX,notG⟩ := mem_sdiff.mp hB
      have out : withLetter p.2 ∉ H := fun h => notG (mem_filter.mpr ⟨hBX,h⟩)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hA).2,
        mem_sdiff.mpr ⟨land hBX,out⟩⟩, (same _ _).trans adj⟩
    intro p _ q _ eq
    exact Prod.ext (inj (congrArg Prod.fst eq)) (inj (congrArg Prod.snd eq))
  have h := johnson_bound cardY hr hrn G gsub
  rw [gcard] at h
  refine ⟨h.trans (Nat.mul_le_mul_left _ edges),?_⟩
  have le := card_le_card gsub
  rw [gcard,show X = powersetCard r univ from rfl,card_powersetCard,card_univ,cardY] at le
  exact le

end PrivateTags

namespace PrivateTags
open Finset

variable {n : ℕ}

/-- Letters taking a face outside the downwards closure of F. -/
def exits (F : Finset (Finset (Fin n))) (T : Finset (Fin n)) :=
  univ.filter fun b => ¬ ∃ M ∈ F, insert b T ⊆ M

private lemma exits_inf (F : Finset (Finset (Fin n))) (T : Finset (Fin n))
    (h : ∃ M ∈ F, T ⊆ M) :
    exits F T = truncatedInf (F.image (fun M => Mᶜ)) Tᶜ := by
  obtain ⟨M, hM, hT⟩ := h
  have hc : Mᶜ ∈ F.image (fun N => Nᶜ) := mem_image.mpr ⟨M, hM, rfl⟩
  have hl : Mᶜ ≤ Tᶜ := compl_le_compl_iff_le.mpr hT
  rw [truncatedInf_of_mem ⟨Mᶜ, hc, hl⟩]
  apply le_antisymm
  · apply (le_inf'_iff _ _).mpr
    intro S hS
    obtain ⟨h, hle⟩ := mem_filter.mp hS
    obtain ⟨N, hN, rfl⟩ := mem_image.mp h
    intro b hb
    exact mem_compl.mpr (fun he => (mem_filter.mp hb).2
      ⟨N, hN, insert_subset he (compl_le_compl_iff_le.mp hle)⟩)
  · intro b hb
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rintro ⟨N, hN, hsub⟩
    have hc' : Nᶜ ∈ F.image (fun P => Pᶜ) := mem_image.mpr ⟨N, hN, rfl⟩
    have hl' : Nᶜ ≤ Tᶜ := compl_le_compl_iff_le.mpr (subset_insert _ _ |>.trans hsub)
    have hbc : b ∈ Nᶜ := inf'_le id (mem_filter.mpr ⟨hc',hl'⟩) hb
    exact mem_compl.mp hbc (hsub (mem_insert_self _ _))

private lemma boundary_denom (T : Finset (Fin n)) (ht : T ≠ univ) :
    (n : ℚ) * ((n-1).choose T.card : ℚ) =
      (Tᶜ.card : ℚ) * (n.choose Tᶜ.card : ℚ) := by
  have lt : T.card < n := by simpa only [Fintype.card_fin] using (card_lt_iff_ne_univ T).mpr ht
  rw [card_compl, Fintype.card_fin, Nat.choose_symm lt.le]
  have e := Nat.choose_mul_succ_eq (n-1) T.card
  rw [show n-1+1 = n by omega] at e
  rw [mul_comm, mul_comm ((n-T.card : ℕ) : ℚ)]
  exact_mod_cast e

/-- Ahlswede–Zhang counts the edges from faces to nonfaces with their
Boolean lattice weights. -/
theorem boundary_sum (F : Finset (Finset (Fin n))) (hne : F.Nonempty) (hp : univ ∉ F) :
    (∑ T ∈ univ.filter (fun T => ∃ M ∈ F, T ⊆ M),
      (exits F T).card / ((n : ℚ) * ((n-1).choose T.card : ℚ))) = 1 := by
  let G := F.image (fun M => Mᶜ)
  have nonempty : G.Nonempty := hne.image _
  have proper : ∅ ∉ G := by
    intro he
    obtain ⟨M,hM,eq⟩ := mem_image.mp he
    exact hp ((compl_eq_empty_iff M).mp eq ▸ hM)
  have : Nonempty (Fin n) := by
    obtain ⟨M, hM⟩ := hne
    have lt : M.card < n := by
      simpa only [Fintype.card_fin] using (card_lt_iff_ne_univ M).mpr (fun e => hp (e ▸ hM))
    exact ⟨⟨0, by omega⟩⟩
  let e : Finset (Fin n) ≃ Finset (Fin n) :=
    ⟨fun S => Sᶜ, fun S => Sᶜ, compl_compl, compl_compl⟩
  rw [← AhlswedeZhang.infSum_eq_one nonempty proper, AhlswedeZhang.infSum,
    Fintype.card_fin, sum_filter]
  apply Fintype.sum_equiv e
  intro T
  change _ = (truncatedInf G Tᶜ).card / ((Tᶜ.card : ℚ) * (n.choose Tᶜ.card : ℚ))
  by_cases h : ∃ M ∈ F, T ⊆ M
  · have ht : T ≠ univ := by
      obtain ⟨M, hM, hT⟩ := h
      rintro rfl
      exact hp (Subset.antisymm (subset_univ M) hT ▸ hM)
    rw [if_pos h, exits_inf F T h, boundary_denom T ht]
  · have out : Tᶜ ∉ upperClosure G := by
      rintro ⟨S, hS, hle⟩
      obtain ⟨M,hM,rfl⟩ := mem_image.mp hS
      exact h ⟨M, hM, compl_le_compl_iff_le.mp hle⟩
    rw [if_neg h, truncatedInf_of_notMem out]
    simp

/-- All faces covered by just M have the same set of exiting letters. -/
theorem exits_private (F : Finset (Finset (Fin n))) (M T : Finset (Fin n))
    (hM : M ∈ F) (hT : T ⊆ M) (unique : ∀ N ∈ F, T ⊆ N → N = M) :
    exits F T = Mᶜ := by
  ext b
  rw [exits, mem_filter, mem_compl]
  refine ⟨fun h hb => h.2 ⟨M,hM,insert_subset hb hT⟩, fun h => ⟨mem_univ _, ?_⟩⟩
  rintro ⟨N, hN, hsub⟩
  have eq := unique N hN ((subset_insert _ _).trans hsub)
  exact h (eq ▸ hsub (mem_insert_self _ _))

theorem max_weight (F : Finset (Finset (Fin n)))
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) (hp : univ ∉ F)
    (M : Finset (Fin n)) (hM : M ∈ F) :
    (exits F M).card / ((n : ℚ) * ((n-1).choose M.card : ℚ)) =
      1 / (n.choose M.card : ℚ) := by
  have ne : M ≠ univ := fun e => hp (e ▸ hM)
  have lt : M.card < n := by simpa only [Fintype.card_fin] using (card_lt_iff_ne_univ M).mpr ne
  rw [exits_private F M M hM Subset.rfl (fun N hN hs => (ha.eq hM hN hs).symm),
    boundary_denom M ne, card_compl, Fintype.card_fin, Nat.choose_symm lt.le]
  have pos : 0 < ((n-M.card : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  field_simp

theorem marked_weight (F : Finset (Finset (Fin n)))
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) (hp : univ ∉ F)
    (M : Finset (Fin n)) (hM : M ∈ F) (j : Fin n) (hj : j ∈ M)
    (priv : ∀ N ∈ F, M.erase j ⊆ N → N = M) :
    (exits F M).card / ((n : ℚ) * ((n-1).choose M.card : ℚ)) +
      (exits F (M.erase j)).card / ((n : ℚ) * ((n-1).choose (M.erase j).card : ℚ)) =
      1 / ((n-1).choose (M.erase j).card : ℚ) := by
  have lt : M.card < n := by
    simpa only [Fintype.card_fin] using (card_lt_iff_ne_univ M).mpr (fun e => hp (e ▸ hM))
  have pM := card_pos.mpr (show M.Nonempty from ⟨j,hj⟩)
  rw [max_weight F ha hp M hM, exits_private F M _ hM (erase_subset _ _) priv,
    card_compl, Fintype.card_fin, card_erase_of_mem hj]
  have e := Nat.add_one_mul_choose_eq (n-1) (M.card-1)
  rw [show n-1+1 = n by omega, show M.card-1+1 = M.card by omega] at e
  have ee : (n : ℚ) * ((n-1).choose (M.card-1) : ℚ) =
      (n.choose M.card : ℚ) * M.card := by exact_mod_cast e
  have pn : (0 : ℚ) < n := Nat.cast_pos.mpr (by omega)
  have pp : 0 < (n.choose M.card : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos lt.le)
  have pq : 0 < ((n-1).choose (M.card-1) : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [Nat.cast_sub lt.le]
  field_simp
  linarith

end PrivateTags

namespace PrivateTags
open Finset

variable {n : ℕ} {F B : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}

/-- An outgoing swap from M to S is recorded by a free boundary edge (T,b)
and a letter c different from b. When c is outside T we can recover M
directly. When c lies inside T we recover the private face of M instead. -/
private def records (B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n)
    (j : Fin n) (M S T : Finset (Fin n)) (b c : Fin n) : Prop :=
  M ∈ B ∧ lab M = j ∧ c ≠ b ∧
  ((c ∉ T ∧ j ∈ T ∧ M = insert c T ∧ S = insert b T) ∨
   (c ∈ T ∧ j ∉ T ∧ M.erase j = insert b (T.erase c) ∧ S = insert j T))

private lemma record_unique (ok : labelsOk F B lab)
    {j k : Fin n} {M S N U T : Finset (Fin n)} {b c : Fin n}
    (p : records B lab j M S T b c) (q : records B lab k N U T b c) :
    j = k ∧ M = N ∧ S = U := by
  obtain ⟨hM, rfl, _, h|h⟩ := p <;> obtain ⟨hN, rfl, _, g|g⟩ := q
  · have eq := h.2.2.1.trans g.2.2.1.symm
    exact ⟨congrArg lab eq, eq, h.2.2.2.trans g.2.2.2.symm⟩
  · exact (h.1 g.1).elim
  · exact (g.1 h.1).elim
  · have priv : M.erase (lab M) ⊆ N := by
      rw [h.2.2.1, ← g.2.2.1]
      exact erase_subset _ _
    have eq := (ok.2 M hM).2 N (ok.1 hN) priv
    subst N
    exact ⟨rfl, rfl, h.2.2.2.trans g.2.2.2.symm⟩

private lemma not_maximum (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    {T M : Finset (Fin n)} {j : Fin n} (hm : M ∈ F) (sub : T ⊆ M)
    (inside : j ∈ M) (outside : j ∉ T) : T ∉ F := by
  intro ht
  exact outside ((ha.eq ht hm sub).symm ▸ inside)

/-- Write two adjacent words as their common part plus the two swapped letters. -/
private lemma swap_parts {M S : Finset (Fin n)} {r : ℕ}
    (cm : M.card = r+1) (cs : S.card = r+1) (adj : (M \ S).card = 1) :
    ∃ (T : Finset (Fin n)) (a b : Fin n),
      T.card = r ∧ a ∉ T ∧ b ∉ T ∧ a ≠ b ∧ a ∉ S ∧ b ∉ M ∧
      M = insert a T ∧ S = insert b T := by
  obtain ⟨a, ha⟩ := card_eq_one.mp adj
  obtain ⟨b, hb⟩ := card_eq_one.mp ((card_sdiff_comm (cm.trans cs.symm)).symm.trans adj)
  have ⟨am, as'⟩ := mem_sdiff.mp (show a ∈ M \ S by rw [ha]; simp only [mem_singleton])
  have ⟨bs, bm⟩ := mem_sdiff.mp (show b ∈ S \ M by rw [hb]; simp only [mem_singleton])
  have bt : b ∉ M.erase a := fun h => bm (mem_erase.mp h).2
  have ct : (M.erase a).card = r := by rw [card_erase_of_mem am, cm]; omega
  refine ⟨M.erase a, a, b, ct, notMem_erase _ _, bt, fun e => bm (e ▸ am),
    as', bm, (insert_erase am).symm, ?_⟩
  symm
  apply eq_of_subset_of_card_le (insert_subset bs ?_)
  · rw [cs, card_insert_of_notMem bt, ct]
  intro x hx
  obtain ⟨ne, mem⟩ := mem_erase.mp hx
  by_contra miss
  have h := mem_sdiff.mpr ⟨mem, miss⟩
  rw [ha] at h
  exact ne (mem_singleton.mp h)

set_option maxHeartbeats 600000 in
/-- Test whether the swapped word S is still a face. In either case
we obtain an exit of a free face on layer r. -/
private lemma record_exists (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) {j : Fin n} {r : ℕ} {M S : Finset (Fin n)}
    (hs : (M,S) ∈ outgoing j r (marked B lab j r)) :
    ∃ T ∈ freeFaces F B lab, T.card = r ∧
      ∃ b ∈ exits F T, ∃ c, records B lab j M S T b c := by
  obtain ⟨hpair, adj⟩ := mem_filter.mp hs
  obtain ⟨hM, hS⟩ := mem_product.mp hpair
  obtain ⟨hm, lj, cm⟩ := mem_filter.mp hM
  obtain ⟨layer, miss⟩ := mem_sdiff.mp hS
  obtain ⟨_, js, cs⟩ := mem_filter.mp layer
  change M ∈ B at hm
  change lab M = j at lj
  change M.card = r + 1 at cm
  change j ∈ S at js
  change S.card = r + 1 at cs
  have mf := ok.1 hm
  have ⟨jm, priv⟩ := ok.2 M hm
  rw [lj] at jm priv
  obtain ⟨T, a, b, ct, at', bt, ab, as', bm, em, es⟩ := swap_parts cm cs adj
  have aj : a ≠ j := fun e => as' (e.symm ▸ js)
  have bj : b ≠ j := fun e => bm (e.symm ▸ jm)
  have jt : j ∈ T := by
    rw [em] at jm
    exact (mem_insert.mp jm).resolve_left (Ne.symm aj)
  by_cases face : ∃ W ∈ F, S ⊆ W
  · obtain ⟨W, hw, sw⟩ := face
    have uw : S.erase j ⊆ W := (erase_subset _ _).trans sw
    have bu : b ∈ S.erase j := mem_erase.mpr ⟨bj, by rw [es]; simp only [mem_insert, true_or]⟩
    have cu : (S.erase j).card = r := by rw [card_erase_of_mem js, cs]; omega
    have recov : M.erase j = insert a ((S.erase j).erase b) := by
      have bt' : b ∉ T.erase j := fun h => bt (mem_erase.mp h).2
      rw [em, es, erase_insert_of_ne aj, erase_insert_of_ne bj, erase_insert bt']
    refine ⟨S.erase j, mem_filter.mpr ⟨mem_univ _, ⟨W, hw, uw⟩,
      not_maximum ha hw uw (sw js) (notMem_erase _ _), ?_⟩, cu,
      a, mem_filter.mpr ⟨mem_univ _, ?_⟩, b, hm, lj, Ne.symm ab,
      .inr ⟨bu, notMem_erase _ _, recov, (insert_erase js).symm⟩⟩
    · intro N hn eq
      have hwN : W = N := (ok.2 N hn).2 W hw (eq ▸ uw)
      subst W
      have cn : (N.erase (lab N)).card = N.card - 1 :=
        card_erase_of_mem (ok.2 N hn).1
      have size := congrArg Finset.card eq
      have sn : S = N := eq_of_subset_of_card_le sw (by omega)
      subst N
      have jl := (erase_inj S js).mp eq
      exact miss (mem_filter.mpr ⟨hn, jl.symm, cs⟩)
    · rintro ⟨N, hn, hsub⟩
      have hin : M.erase j ⊆ N := by
        rw [recov]
        exact (insert_subset (mem_insert_self _ _)
          ((erase_subset _ _).trans (subset_insert _ _))).trans hsub
      have eq := priv N hn hin
      exact bm (eq ▸ hsub (mem_insert_of_mem bu))
  · have tm : T ⊆ M := by rw [em]; exact subset_insert _ _
    refine ⟨T, mem_filter.mpr ⟨mem_univ _, ⟨M, mf, tm⟩,
      not_maximum ha mf tm (by rw [em]; exact mem_insert_self _ _) at', ?_⟩, ct,
      b, mem_filter.mpr ⟨mem_univ _, by rwa [← es]⟩, a, hm, lj, ab,
      .inl ⟨at', jt, em, es⟩⟩
    intro N hn eq
    have mn : M = N := (ok.2 N hn).2 M mf (eq ▸ tm)
    subst N
    rw [lj] at eq
    exact (notMem_erase j M) (eq ▸ jt)


private lemma allocate {α β : Type} {s : Finset α} {t : Finset β} (R : α → β → Prop)
    (exists_record : ∀ a ∈ s, ∃ b ∈ t, R a b)
    (unique : ∀ a a' b, R a b → R a' b → a = a') : s.card ≤ t.card := by
  let f : s → t := fun a =>
    ⟨(exists_record _ a.property).choose, (exists_record _ a.property).choose_spec.1⟩
  have hf (a : s) : R a (f a) := (exists_record _ a.property).choose_spec.2
  apply card_le_card_of_injective (f := f)
  intro a a' eq
  apply Subtype.ext
  exact unique a a' (f a') (by rw [← eq]; exact hf a) (hf a')

/-- Each directed swap receives a distinct record in the sum of the
allowed letter sets over all free boundary edges at this rank. -/
private lemma record_bound (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (r : ℕ) (J : Finset (Fin n))
    (K : Finset (Fin n) → Fin n → Finset (Fin n)) (d : ℕ)
    (letters : ∀ j ∈ J, ∀ T b c, c ≠ b → (c ∈ T ↔ j ∉ T) → c ∈ K T b)
    (size : ∀ T ∈ freeFaces F B lab, T.card = r → ∀ b ∈ exits F T, (K T b).card ≤ d) :
    (∑ j ∈ J, (outgoing j r (marked B lab j r)).card) ≤
      d * (∑ T ∈ (freeFaces F B lab).filter (fun T => T.card = r), (exits F T).card) := by
  let H := (freeFaces F B lab).filter (fun T => T.card = r)
  let src := J.sigma (α := fun _ => Finset (Fin n) × Finset (Fin n))
    (fun j => outgoing j r (marked B lab j r))
  let dst := H.sigma (α := fun _ => Σ _ : Fin n, Fin n)
    (fun T => (exits F T).sigma (α := fun _ => Fin n) (K T))
  have le : src.card ≤ dst.card := by
    refine allocate (fun e x => records B lab e.1 e.2.1 e.2.2 x.1 x.2.1 x.2.2) ?_ ?_
    · rintro ⟨j, M, S⟩ he
      obtain ⟨hj, hs⟩ := mem_sigma.mp he
      obtain ⟨T, ht, ct, b, hb, c, hrec⟩ := record_exists ha ok hs
      have side : c ∈ T ↔ j ∉ T := by
        rcases hrec.2.2.2 with h|h
        · exact ⟨fun h' => (h.1 h').elim, fun h' => (h' h.2.1).elim⟩
        · exact ⟨fun _ => h.2.1, fun _ => h.1⟩
      have hc := letters j hj T b c hrec.2.2.1 side
      exact ⟨⟨T, b, c⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨ht,ct⟩,
        mem_sigma.mpr ⟨hb,hc⟩⟩, hrec⟩
    · rintro ⟨j,M,S⟩ ⟨k,N,U⟩ ⟨T,b,c⟩ h₁ h₂
      obtain ⟨ej, em, es⟩ := record_unique ok h₁ h₂
      change j = k at ej
      change M = N at em
      change S = U at es
      rw [ej,em,es]
  rw [← card_sigma]
  refine le.trans ?_
  dsimp only [dst, H]
  rw [card_sigma, mul_sum]
  refine sum_le_sum fun T hT => ?_
  obtain ⟨ht, ct⟩ := mem_filter.mp hT
  rw [card_sigma]
  calc
    _ ≤ ∑ _b ∈ exits F T, d := sum_le_sum (size T ht ct)
    _ = _ := by rw [sum_const_nat (fun _ _ => rfl), mul_comm]

/-- At fixed label j the two kinds of records use disjoint sets of
boundary edges, according to whether the lower endpoint contains j. -/
theorem charge_class (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (j : Fin n) (r : ℕ) (_hr : r ≤ n-1) :
    (outgoing j r (marked B lab j r)).card ≤ max r (n-1-r) *
      (∑ T ∈ (freeFaces F B lab).filter (fun T => T.card = r), (exits F T).card) := by
  let K (T : Finset (Fin n)) (b : Fin n) := if j ∈ T then (insert b T)ᶜ else T
  rw [← sum_singleton (a := j) (f := fun k => (outgoing k r (marked B lab k r)).card)]
  refine record_bound ha ok r {j} K _ ?_ ?_
  · intro k hk T b c ne side
    have eq := mem_singleton.mp hk
    subst k
    unfold K
    split
    · rename_i h
      exact mem_compl.mpr (fun hin => (mem_insert.mp hin).elim ne (fun he => side.mp he h))
    · rename_i h
      exact side.mpr h
  · intro T ht ct b hb
    unfold K
    split
    · have nb : b ∉ T := by
        intro hin
        obtain ⟨M, hm, sub⟩ := (mem_filter.mp ht).2.1
        exact (mem_filter.mp hb).2 ⟨M, hm, insert_subset (sub hin) sub⟩
      rw [card_compl, Fintype.card_fin, card_insert_of_notMem nb, ct]
      omega
    · rw [ct]
      exact Nat.le_max_left _ _

/-- Across all labels, c may be any letter except the exiting letter b. -/
theorem charge_total (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (r : ℕ) (_hr : r ≤ n-1) :
    (∑ j, (outgoing j r (marked B lab j r)).card) ≤ (n-1) *
      (∑ T ∈ (freeFaces F B lab).filter (fun T => T.card = r), (exits F T).card) := by
  refine record_bound ha ok r univ (fun _ b => univ.erase b) _ ?_ ?_
  · intro j hj T b c ne _
    exact mem_erase.mpr ⟨ne, mem_univ _⟩
  · intro T ht ct b hb
    rw [card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]

end PrivateTags

namespace PrivateTags
open Finset
variable {n : ℕ} {F B : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}

/-- Central ranks on the ground set with one distinguished letter removed. -/
def I (n : ℕ) : Finset ℕ :=
  (range n).filter fun r => r ≤ n-1-r+1 ∧ n-1-r ≤ r+1

/-- Boundary mass remaining after the basic contributions of marked and
unmarked maximal words have been charged. -/
def L (F B : Finset (Finset (Fin n))) : ℚ :=
  ((n-1).choose ((n-1)/2) : ℚ) - B.card -
    (if n = 9 then 5/9 else 1/2) * ((F.card : ℚ) - B.card)

private def charge (F : Finset (Finset (Fin n))) (T : Finset (Fin n)) : ℚ :=
  ((n-1).choose ((n-1)/2) : ℚ) *
    ((exits F T).card / ((n : ℚ) * ((n-1).choose T.card : ℚ)))

private theorem small_rank (n a : ℕ) (ha : a < (n-1)/2) :
    (n-1).choose a * (n/2+1) ≤ (n-1).choose ((n-1)/2) * (n/2) := by
  have first : (n-1).choose a * (a+1+1) ≤ (n-1).choose ((n-1)/2) * (a+1) := by
    calc
      _ ≤ (n-1).choose a * (n-1-a) := Nat.mul_le_mul_left _ (by omega)
      _ = (n-1).choose (a+1) * (a+1) := (Nat.choose_succ_right_eq _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.choose_le_middle _ _)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ n/2 by omega)
  rw [hd, show a+1+d+1 = a+1+1+d by omega, Nat.mul_add _ _ d, Nat.mul_add _ _ d]
  exact add_le_add first (Nat.mul_le_mul_right _ (Nat.choose_le_middle _ _))

/-- The gap to the middle binomial coefficient pays at least 1/K outside I. -/
private theorem off_center (hn : 9 ≤ n) {a : ℕ} (ha : a < n) (ho : a ∉ I n) :
    1 + 1 / ((n/2 : ℕ) : ℚ) ≤
      ((n-1).choose ((n-1)/2) : ℚ) / ((n-1).choose a : ℚ) := by
  have hb : (n-1).choose a * (n/2+1) ≤ (n-1).choose ((n-1)/2) * (n/2) := by
    simp only [I, mem_filter, mem_range, ha, true_and] at ho
    by_cases h : a < (n-1)/2
    · exact small_rank n a h
    · rw [← Nat.choose_symm (show a ≤ n-1 by omega)]
      exact small_rank n _ (by omega)
  have hc : 0 < ((n-1).choose a : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hk : 0 < ((n/2 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hq : ((n-1).choose a : ℚ) * (((n/2 : ℕ) : ℚ) + 1) ≤
      ((n-1).choose ((n-1)/2) : ℚ) * ((n/2 : ℕ) : ℚ) := by exact_mod_cast hb
  field_simp
  linarith

private theorem unmarked_ratio (hn : 9 ≤ n) {a : ℕ} (ha : a ≤ n) :
    (if n = 9 then 5/9 else 1/2 : ℚ) ≤
      ((n-1).choose ((n-1)/2) : ℚ) / (n.choose a : ℚ) := by
  have hc : 0 < (n.choose a : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos ha)
  rw [le_div_iff₀ hc]
  split_ifs with h
  · subst n
    have hh : ((9 : ℕ).choose a : ℚ) ≤ 126 := by
      exact_mod_cast (Nat.choose_le_middle a 9).trans (show (9:ℕ).choose (9/2) ≤ 126 by decide)
    rw [show (9-1 : ℕ).choose ((9-1)/2) = 70 by decide]
    linarith
  · have hb : n.choose a ≤ 2 * (n-1).choose ((n-1)/2) := by
      have eq : n.choose (n/2) =
          (n-1).choose (n/2-1) + (n-1).choose (n/2) := by
        have h' := Nat.choose_succ_succ' (n-1) (n/2-1)
        rw [show n-1+1 = n by omega, show n/2-1+1 = n/2 by omega] at h'
        exact h'
      rw [two_mul]
      exact (Nat.choose_le_middle a n).trans (eq.le.trans
        (add_le_add (Nat.choose_le_middle _ _) (Nat.choose_le_middle _ _)))
    have hh : (n.choose a : ℚ) ≤ 2 * ((n-1).choose ((n-1)/2) : ℚ) := by
      exact_mod_cast hb
    linarith

private theorem no_full (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : 1 < F.card) : univ ∉ F := by
  intro hall
  apply not_le_of_gt hm
  exact card_le_one.mpr fun A hA D hD =>
    (ha.eq hA hall (subset_univ A)).trans (ha.eq hD hall (subset_univ D)).symm

/-- Deleting the chosen letter is injective on the marked words and never
produces a maximal word. These are precisely the extra faces charged to B. -/
private theorem decompose (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : 1 < F.card) (ok : labelsOk F B lab) :
    (∑ T ∈ freeFaces F B lab, charge F T) +
      ((∑ M ∈ F \ B, charge F M) +
       ∑ M ∈ B, (charge F M + charge F (M.erase (lab M)))) =
      ((n-1).choose ((n-1)/2) : ℚ) := by
  let D (M : Finset (Fin n)) := M.erase (lab M)
  let H := univ.filter (fun T => ∃ M ∈ F, T ⊆ M)
  have hinj : Set.InjOn D B := by
    intro M hM N hN h
    apply ((ok.2 M hM).2 N (ok.1 hN) _).symm
    change D M ⊆ N
    rw [h]
    exact erase_subset _ _
  have hdis : Disjoint F (B.image D) := by
    refine disjoint_left.mpr ?_
    intro T ht hd
    obtain ⟨M, hM, rfl⟩ := mem_image.mp hd
    exact (erase_ne_self.mpr (ok.2 M hM).1)
      (ha.eq ht (ok.1 hM) (erase_subset _ _))
  have hs : F ∪ B.image D ⊆ H := by
    intro T ht
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp ht with h|h
    · exact ⟨T, h, Subset.rfl⟩
    · obtain ⟨M, hM, rfl⟩ := mem_image.mp h
      exact ⟨M, ok.1 hM, erase_subset _ _⟩
  have he : H \ (F ∪ B.image D) = freeFaces F B lab := by
    ext T
    simp only [mem_sdiff, H, mem_filter, mem_univ, true_and, mem_union, mem_image,
      not_or, not_exists, not_and, D, freeFaces]
    simp only [ne_eq, eq_comm]
  have hw : (∑ T ∈ H, charge F T) = ((n-1).choose ((n-1)/2) : ℚ) := by
    unfold charge H
    rw [← mul_sum, boundary_sum F (card_pos.mp (by omega)) (no_full ha hm), mul_one]
  have sp := sum_sdiff (f := charge F) hs
  rw [he, sum_union hdis, sum_image hinj, ← sum_sdiff (f := charge F) ok.1, hw,
    add_assoc (∑ M ∈ F \ B, charge F M), ← sum_add_distrib] at sp
  exact sp

/-- Regroup the central marked words by rank and label. -/
theorem marked_count (ok : labelsOk F B lab) :
    (∑ r ∈ I n, ∑ j : Fin n, ((marked B lab j r).card : ℚ)) =
      ((B.filter fun M => M.card - 1 ∈ I n).card : ℚ) := by
  calc
    _ = ∑ r ∈ I n, ∑ M ∈ B.filter (fun M => M.card - 1 = r), (1 : ℚ) := by
      refine sum_congr rfl fun r _ => ?_
      rw [← sum_fiberwise _ lab (fun _ => (1 : ℚ))]
      refine sum_congr rfl fun j _ => ?_
      have he : marked B lab j r =
          (B.filter fun M => M.card - 1 = r).filter (fun M => lab M = j) := by
        ext M
        simp only [marked, mem_filter]
        by_cases h : M ∈ B
        · have pos := card_pos.mpr (show M.Nonempty from ⟨_, (ok.2 M h).1⟩)
          have iff : M.card - 1 = r ↔ M.card = r+1 := by omega
          simp only [iff, h, true_and, and_comm]
        · simp only [h, false_and]
      rw [he, sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      rw [sum_fiberwise_eq_sum_filter B (I n) (fun M => M.card - 1) (fun _ => (1 : ℚ)),
        sum_const, nsmul_eq_mul, mul_one]

set_option maxHeartbeats 600000 in
private theorem pay_unmarked (hn : 9 ≤ n)
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : 1 < F.card) (ok : labelsOk F B lab) :
    (if n = 9 then 5/9 else 1/2 : ℚ) * ((F.card : ℚ) - B.card) ≤
      ∑ M ∈ F \ B, charge F M := by
  calc
    _ = ∑ _M ∈ F \ B, (if n = 9 then 5/9 else 1/2 : ℚ) := by
      rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset ok.1, Nat.cast_sub (card_le_card ok.1),
        mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun M hM => ?_
      rw [charge, max_weight F ha (no_full ha hm) M (mem_sdiff.mp hM).1,
        ← mul_div_assoc, mul_one]
      exact unmarked_ratio hn (by simpa only [Fintype.card_fin] using card_le_univ M)

set_option maxHeartbeats 600000 in
private theorem pay_marked (hn : 9 ≤ n)
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : 1 < F.card) (ok : labelsOk F B lab) :
    (B.card : ℚ) + ((B.card : ℚ) - ∑ r ∈ I n, ∑ j : Fin n,
      ((marked B lab j r).card : ℚ)) / ((n/2 : ℕ) : ℚ) ≤
      ∑ M ∈ B, (charge F M + charge F (M.erase (lab M))) := by
  rw [marked_count ok]
  calc
    _ = ∑ M ∈ B, (1 + (1 - (if M.card - 1 ∈ I n then 1 else 0 : ℚ)) /
        ((n/2 : ℕ) : ℚ)) := by
      simp only [div_eq_mul_inv, sum_add_distrib, ← sum_mul, sum_sub_distrib,
        ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun M hM => ?_
      obtain ⟨hj, hp⟩ := ok.2 M hM
      have lt : M.card < n := by
        simpa only [Fintype.card_fin] using (card_lt_iff_ne_univ M).mpr
          (fun e => no_full ha hm (e ▸ ok.1 hM))
      rw [charge, charge, ← mul_add, marked_weight F ha (no_full ha hm) M (ok.1 hM)
        (lab M) hj hp, card_erase_of_mem hj, ← mul_div_assoc, mul_one]
      split_ifs with h
      · rw [sub_self, zero_div, add_zero]
        have hc : 0 < ((n-1).choose (M.card-1) : ℚ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        rw [le_div_iff₀ hc, one_mul]
        exact_mod_cast Nat.choose_le_middle (M.card-1) (n-1)
      · rw [sub_zero]
        exact off_center hn (by omega) h

set_option maxHeartbeats 600000 in
private theorem pay_free (hn : 9 ≤ n) (F B : Finset (Finset (Fin n)))
    (lab : Finset (Fin n) → Fin n) :
    (∑ r ∈ I n, ((∑ T ∈ (freeFaces F B lab).filter (fun T => T.card = r),
        (exits F T).card : ℕ) : ℚ) / (n : ℚ)) ≤
      ∑ T ∈ freeFaces F B lab, charge F T := by
  let G := freeFaces F B lab
  calc
    _ = ∑ r ∈ I n, ∑ T ∈ G.filter (fun T => T.card = r), ((exits F T).card : ℚ) / n := by
      refine sum_congr rfl fun r _ => ?_
      rw [Nat.cast_sum]
      simp only [G, div_eq_mul_inv, sum_mul]
    _ = ∑ T ∈ G.filter (fun T => T.card ∈ I n), ((exits F T).card : ℚ) / n :=
      sum_fiberwise_eq_sum_filter G (I n) Finset.card (fun T => ((exits F T).card : ℚ) / n)
    _ ≤ ∑ T ∈ G.filter (fun T => T.card ∈ I n), charge F T := by
      refine sum_le_sum fun T hT => ?_
      have ht : T.card < n := mem_range.mp (mem_filter.mp (mem_filter.mp hT).2).1
      have hc : 0 < ((n-1).choose T.card : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hp : (0 : ℚ) < n := Nat.cast_pos.mpr (by omega)
      have hr : ((n-1).choose T.card : ℚ) ≤ ((n-1).choose ((n-1)/2) : ℚ) := by
        exact_mod_cast Nat.choose_le_middle T.card (n-1)
      rw [charge, ← mul_div_assoc]
      field_simp
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℚ) (exits F T).card)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by
      unfold charge
      positivity

/-- The Ahlswede–Zhang identity pays for the basic charges, the central free
boundary and a surcharge of 1/K for every noncentral marked word. -/
theorem ledger_nat (hn : 9 ≤ n)
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : 1 < F.card) (ok : labelsOk F B lab) :
    0 ≤ L F B ∧
    (∑ r ∈ I n, ((∑ T ∈ (freeFaces F B lab).filter (fun T => T.card = r),
        (exits F T).card : ℕ) : ℚ) / (n : ℚ)) +
      ((B.card : ℚ) - ∑ r ∈ I n, ∑ j : Fin n, ((marked B lab j r).card : ℚ)) /
        ((n/2 : ℕ) : ℚ) ≤ L F B := by
  have hd := decompose ha hm ok
  have hf := pay_free hn F B lab
  have hu := pay_unmarked hn ha hm ok
  have hb := pay_marked hn ha hm ok
  have hnon : 0 ≤ ((B.card : ℚ) - ∑ r ∈ I n, ∑ j : Fin n, ((marked B lab j r).card : ℚ)) /
      ((n/2 : ℕ) : ℚ) := by
    rw [marked_count ok]
    refine div_nonneg (sub_nonneg.mpr ?_) (by positivity)
    exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have hpos : 0 ≤ ∑ T ∈ freeFaces F B lab, charge F T := by
    refine sum_nonneg fun _ _ => ?_
    unfold charge
    positivity
  unfold L
  constructor <;> linarith

end PrivateTags

namespace PrivateTags

set_option maxHeartbeats 600000 in
/-- Starting at ten letters, the middle layer dominates this quadratic. -/
private lemma large_middle (m : ℕ) (hm : 10 ≤ m) :
    5 * m^2 ≤ 2 * m.choose (m/2) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have step : 3 * m.choose (m/2) ≤ 2 * (m+1).choose ((m+1)/2) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < m/2+1 by omega)
      have lo := Nat.mul_le_mul_left (m.choose (m/2))
        (show 3 * (m/2+1) ≤ 2 * (m+1) by omega)
      have hi := Nat.mul_le_mul_right (m/2+1) (Nat.choose_le_middle (m/2+1) (m+1))
      linarith only [lo, hi, Nat.add_one_mul_choose_eq m (m/2)]
    nlinarith [Nat.mul_le_mul_left m hm]

theorem room (n : ℕ) (hn : 9 ≤ n) :
    (2*(n : ℚ) + ((n/2 : ℕ) : ℚ)) *
        (if n=9 then 23/9 else ((n : ℚ)-3)/2) <
      ((n-1).choose ((n-1)/2) : ℚ) - ((n : ℚ)-2) := by
  by_cases n9 : n = 9
  · subst n9
    norm_num [show (8 : ℕ).choose 4 = 70 by decide]
  by_cases n10 : n = 10
  · subst n10
    norm_num [show (9 : ℕ).choose 4 = 126 by decide]
  rw [if_neg n9]
  have low : (9 : ℚ) ≤ n := by exact_mod_cast hn
  have div : ((n/2 : ℕ) : ℚ) ≤ n := by exact_mod_cast (show n/2 ≤ n by omega)
  have bound : 5 * ((n : ℚ)-1)^2 ≤ 2 * ((n-1).choose ((n-1)/2) : ℚ) := by
    rw [← Nat.cast_one (R := ℚ), ← Nat.cast_sub (show 1 ≤ n by omega)]
    exact_mod_cast large_middle (n-1) (by omega)
  nlinarith [mul_le_mul_of_nonneg_right div (show (0 : ℚ) ≤ n-3 by linarith)]


set_option maxHeartbeats 600000 in
/-- The two losses in the lower bound for the class size can be paid
from the same binomial estimate. Here m=n-1, l=s-1, k=⌊n/2⌋, t=n-3. -/
private lemma margin (n m l k t W a d e : ℕ)
    (pm : 0 < m) (pl : 0 < l) (mn : m ≤ n) (kk : 5 ≤ k)
    (km : k ≤ m) (kl : 2*k ≤ 3*l) (small : n*t < m^2)
    (mid : 5*m^2 ≤ 2*W) (size : m*W ≤ m*a + 2*d)
    (budget : 2*d + n*k*e ≤ n*k*t) : 5*l*e + 2*d < l*a := by
  have se : 5*m*l ≤ n*k*(m+l) := by
    have low : 5*m ≤ n*k := by rw [mul_comm]; exact Nat.mul_le_mul mn kk
    exact Nat.mul_le_mul low (by omega)
  have cost : 2*k*(m+l) ≤ 5*m*l := by
    linarith only [Nat.mul_le_mul_right m kl, Nat.mul_le_mul_right l km]
  have room' : n*k*t*(m+l) < W*m*l := by
    have pos : 0 < 5*m*l := by positivity
    linarith only [Nat.mul_le_mul_left (n*t) cost, Nat.mul_lt_mul_of_pos_right small pos,
      Nat.mul_le_mul_right (m*l) mid]
  apply Nat.lt_of_mul_lt_mul_left (a := m)
  linarith only [room', Nat.mul_le_mul_right (m+l) budget,
    Nat.mul_le_mul_right e se, Nat.mul_le_mul_right l size]

theorem affordable (n r s a d e : ℕ) (hn : 9 ≤ n) (dim : n = r+s+1)
    (c1 : r ≤ s+1) (c2 : s ≤ r+1)
    (half : (n-1)*((n-1).choose ((n-1)/2) - a) ≤ 2*d)
    (cap : (d : ℚ) ≤ n * ((n/2 : ℕ) : ℚ) *
      ((if n=9 then 23/9 else ((n : ℚ)-3)/2) - (e : ℚ)/2)) :
    5*(r+1)*(s-1)*e + (5*(r+1)-4*s+4)*d < (5*(r+1)-4*s)*(s-1)*a := by
  by_cases n9 : n = 9
  · subst n9
    have cost : d + 18*e ≤ 92 := by
      have h : (d : ℚ) + 18*e ≤ 92 := by norm_num at cap; linarith
      exact_mod_cast h
    rw [show r=4 by omega, show s=4 by omega]
    norm_num [show (8 : ℕ).choose 4 = 70 by decide] at half ⊢
    omega
  by_cases n10 : n = 10
  · subst n10
    have cost : d + 25*e ≤ 175 := by
      have h : (d : ℚ) + 25*e ≤ 175 := by norm_num at cap; linarith
      exact_mod_cast h
    norm_num [show (9 : ℕ).choose 4 = 126 by decide] at half
    rcases (show r=4 ∧ s=5 ∨ r=5 ∧ s=4 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num <;> omega
  have budget : 2*d + n*(n/2)*e ≤ n*(n/2)*(n-3) := by
    have h : 2*(d : ℚ) + n*((n/2 : ℕ) : ℚ)*e ≤ n*((n/2 : ℕ) : ℚ)*((n-3 : ℕ) : ℚ) := by
      rw [if_neg n9] at cap
      rw [Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_ofNat]
      linarith only [cap]
    exact_mod_cast h
  have small : n*(n-3) < (n-1)^2 := by
    have a1 : n = (n-3)+3 := by omega
    have a2 : n-1 = (n-3)+2 := by omega
    rw [a2]
    conv_lhs => lhs; rw [a1]
    nlinarith
  rw [Nat.mul_sub] at half
  have paid := margin n (n-1) (s-1) (n/2) (n-3) ((n-1).choose ((n-1)/2)) a d e
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) small
    (large_middle _ (by omega)) (by omega) budget
  let C := 5*(r+1)-4*s
  have pos : 0 < C := by unfold C; omega
  have ce : 5*(r+1) ≤ C*5 := by unfold C; omega
  have cd : C+4 ≤ C*2 := by unfold C; omega
  linarith only [Nat.mul_lt_mul_of_pos_left paid pos,
    Nat.mul_le_mul_right ((s-1)*e) ce, Nat.mul_le_mul_right d cd]

end PrivateTags

namespace PrivateTags
open Finset
variable {n : ℕ} {F B : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}

private def freeCount (F B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n)
    (r : ℕ) := ∑ T ∈ (freeFaces F B lab).filter (fun T => T.card = r), (exits F T).card

private def limitMass (n : ℕ) : ℚ := if n = 9 then 23/9 else ((n:ℚ)-3)/2

private lemma center_facts (hn : 9 ≤ n) {r : ℕ} (h : r ∈ I n) :
    0 < r ∧ r < n-1 ∧ 4 ≤ n-1-r ∧ r ≤ n-1-r+1 ∧ n-1-r ≤ r+1 ∧
    max r (n-1-r) = n/2 ∧ (n-1).choose r = (n-1).choose ((n-1)/2) := by
  obtain ⟨hl,ha,hb⟩ := mem_filter.mp h
  have := mem_range.mp hl
  refine ⟨by omega,by omega,by omega,ha,hb,by omega,?_⟩
  rcases show r = (n-1)/2 ∨ n-1-r = (n-1)/2 by omega with he|he
  · rw [he]
  · rw [← he,Nat.choose_symm (show r ≤ n-1 by omega)]

private lemma minority (w a d m : ℕ) (hw : 0 < w) (ha : 2*a ≤ w)
    (bound : m*a*(w-a) ≤ w*d) : m*a ≤ 2*d := by
  apply Nat.le_of_mul_le_mul_right _ hw
  have := Nat.mul_le_mul_left (m*a) (show w ≤ 2*(w-a) by omega)
  linarith only [this,bound]

private lemma majority (w a d m : ℕ) (hw : 0 < w) (ha : w < 2*a)
    (bound : m*a*(w-a) ≤ w*d) : m*(w-a) ≤ 2*d := by
  apply Nat.le_of_mul_le_mul_right _ hw
  have := Nat.mul_le_mul_left (m*(w-a)) ha.le
  linarith only [this,bound]

set_option maxHeartbeats 600000 in
private lemma small_layers (hn : 9 ≤ n)
    (anti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab)
    (small : ∀ r ∈ I n, ∀ j : Fin n,
      2 * (marked B lab j r).card ≤ (n-1).choose ((n-1)/2)) :
    (∑ r ∈ I n, ∑ j : Fin n, ((marked B lab j r).card : ℚ)) ≤
      2 * (n:ℚ) * (∑ r ∈ I n, (freeCount F B lab r : ℚ) / (n:ℚ)) := by
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨pos,lt,_,_,_,_,eq⟩ := center_facts hn hr
  have count : (∑ j, (marked B lab j r).card) ≤ 2 * freeCount F B lab r := by
    have single (j : Fin n) (_ : j ∈ univ) :
        (n-1) * (marked B lab j r).card ≤
         2 * (outgoing j r (marked B lab j r)).card := by
      refine minority ((n-1).choose r) _ _ _ (Nat.choose_pos lt.le) ?_
        (layer_bound j r pos lt _ (marked_sub ok)).1
      rw [eq]
      exact small r hr j
    have total := sum_le_sum single
    rw [← mul_sum, ← mul_sum] at total
    have ub := charge_total anti ok r lt.le
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n-1 by omega)
    rw [mul_left_comm]
    exact total.trans (Nat.mul_le_mul_left _ ub)
  rw [mul_assoc, mul_div_cancel₀ _ (show (n:ℚ) ≠ 0 by positivity)]
  exact_mod_cast count

end PrivateTags

namespace PrivateTags
open Finset
variable {n : ℕ} {F B : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}

set_option maxHeartbeats 600000 in
private lemma budget (hn : 9 ≤ n) {e : ℕ} (size : F.card = (n-1).choose ((n-1)/2) + e + 1)
    (many : (n-1).choose ((n-1)/2) < B.card + (n-1)) :
    L F B ≤ limitMass n - (e:ℚ)/2 := by
  have b : ((n-1).choose ((n-1)/2) : ℚ) + 2 ≤ B.card + (n : ℚ) := by
    exact_mod_cast (show (n-1).choose ((n-1)/2) + 2 ≤ B.card + n by omega)
  have f : (F.card : ℚ) = (n-1).choose ((n-1)/2) + (e:ℚ) + 1 := by exact_mod_cast size
  unfold L limitMass
  split
  · next he =>
    have ne : (n:ℚ) = 9 := by exact_mod_cast he
    linarith [(Nat.cast_nonneg (α := ℚ) e)]
  · linarith

private lemma center_count (_hn : 9 ≤ n) (ok : labelsOk F B lab) :
    0 ≤ ((B.card : ℚ) - ∑ r ∈ I n, ∑ j : Fin n, ((marked B lab j r).card : ℚ)) /
       ((n/2 : ℕ):ℚ) := by
  rw [marked_count ok]
  exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_filter_le _ _))) (Nat.cast_nonneg _)

set_option maxHeartbeats 600000 in
/-- If no class occupies a majority of its central layer, the outgoing
swaps and the off-center words together consume too much boundary mass. -/
private lemma large_class (hn : 9 ≤ n)
    (anti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : 1 < F.card) (ok : labelsOk F B lab)
    (gap : (2*(n:ℚ) + ((n/2:ℕ):ℚ)) * L F B < B.card) :
    ∃ r ∈ I n, ∃ j : Fin n, (n-1).choose ((n-1)/2) < 2*(marked B lab j r).card := by
  by_contra no
  have small : ∀ r ∈ I n, ∀ j : Fin n,
      2 * (marked B lab j r).card ≤ (n-1).choose ((n-1)/2) :=
    fun r hr j => le_of_not_gt fun h => no ⟨r, hr, j, h⟩
  let X := ∑ r ∈ I n, (freeCount F B lab r : ℚ) / (n:ℚ)
  let Y := ∑ r ∈ I n, ∑ j : Fin n, ((marked B lab j r).card : ℚ)
  have hY : Y ≤ 2*(n:ℚ)*X := small_layers hn anti ok small
  have hX : 0 ≤ X := sum_nonneg fun _ _ => by positivity
  have k : (0:ℚ) < ((n/2:ℕ):ℚ) := Nat.cast_pos.mpr (by omega)
  have h : X + ((B.card:ℚ)-Y) / ((n/2:ℕ):ℚ) ≤ L F B := (ledger_nat hn anti hm ok).2
  have h1 : X ≤ L F B := (le_add_of_nonneg_right (center_count hn ok)).trans h
  have h2 := (div_le_iff₀ k).mp ((le_add_of_nonneg_left hX).trans h)
  linarith only [gap, hY, h2, mul_le_mul_of_nonneg_left h1 (show (0:ℚ) ≤ 2*n by positivity)]

set_option maxHeartbeats 600000 in
private lemma class_cost (hn : 9 ≤ n)
    (anti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : 1 < F.card) (ok : labelsOk F B lab) {r : ℕ} (hr : r ∈ I n) (j : Fin n) :
    ((outgoing j r (marked B lab j r)).card : ℚ) ≤
      (n : ℚ) * ((n/2:ℕ):ℚ) * L F B := by
  have paid : (freeCount F B lab r : ℚ)/(n:ℚ) ≤ L F B := by
    have hu := (ledger_nat hn anti hm ok).2
    exact (single_le_sum (f := fun t => (freeCount F B lab t : ℚ)/(n:ℚ))
      (fun _ _ => by positivity) hr).trans ((le_add_of_nonneg_right (center_count hn ok)).trans hu)
  obtain ⟨_,lt,_,_,_,hk,_⟩ := center_facts hn hr
  have db := charge_class anti ok j r lt.le
  rw [hk] at db
  calc
    _ ≤ ((n/2 : ℕ):ℚ) * (freeCount F B lab r:ℚ) := by exact_mod_cast db
    _ ≤ ((n/2 : ℕ):ℚ) * (L F B * (n:ℚ)) := by
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp paid) (by positivity)
    _ = _ := by ring

end PrivateTags

namespace PrivateTags
open Finset

theorem large_case {n : ℕ} (hn : 9 ≤ n) (F B : Finset (Finset (Fin n)))
    (lab : Finset (Fin n) → Fin n) (anti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (many : (n-1).choose ((n-1)/2) < B.card + (n-1))
    (big : (n-1).choose ((n-1)/2) < F.card) :
    ∃ V : Finset (Finset (Fin n)),
      (∀ T ∈ V, ∀ M ∈ F, ∃ N ∈ F, M ∩ T ⊆ N ∧ N ⊆ T) ∧
      F.card + V.card ≤ (n-1).choose ((n-1)/2) +
        (F.filter fun M => ∃ A ∈ V, ∃ D ∈ V, A ∩ D = M).card := by
  have hw := Nat.choose_pos (show (n-1)/2 ≤ n-1 by omega)
  have hm : 1 < F.card := by omega
  obtain ⟨e,size⟩ : ∃ e : ℕ, F.card = (n-1).choose ((n-1)/2) + e + 1 :=
    ⟨F.card - (n-1).choose ((n-1)/2) - 1, by omega⟩
  have bu := budget hn size many
  have gap : (2*(n:ℚ) + ((n/2:ℕ):ℚ)) * L F B < B.card := by
    have b : ((n-1).choose ((n-1)/2) : ℚ) + 2 ≤ B.card + (n : ℚ) := by
      exact_mod_cast (show (n-1).choose ((n-1)/2) + 2 ≤ B.card + n by omega)
    have ub : L F B ≤ limitMass n := by linarith [(Nat.cast_nonneg (α := ℚ) e)]
    have room' := (mul_le_mul_of_nonneg_left ub
      (show (0:ℚ) ≤ 2*n+ ((n/2:ℕ):ℚ) by positivity)).trans_lt (room n hn)
    linarith only [room',b]
  obtain ⟨r, hr, j, hj⟩ := large_class hn anti hm ok gap
  obtain ⟨pos, lt, lo, c1, c2, _, eq⟩ := center_facts hn hr
  have prod := (layer_bound j r pos lt _ (marked_sub ok)).1
  rw [eq] at prod
  have half := majority _ _ _ _ hw hj prod
  have cap := (class_cost hn anti hm ok hr j).trans (mul_le_mul_of_nonneg_left bu (by positivity))
  exact compress_class anti ok j r (n-1-r) _ e (by omega) c1 c2 lo size
    (affordable n r _ _ _ e hn (by omega) c1 c2 half cap)

end PrivateTags

/-!
## Six letters

The bit of index key A represents A. At each search node, s holds selected
sets and r holds available candidates. The mask d records subsets of no
selected set and p records subsets of at most one. On adding a set, p
retains its bits outside the new down-set and gains all of d. An existing
word can be marked only via p, and a future word only via d. Moving the
selected bits by any transposition must still give a mask at most s OR r
if some maximal representative can be reached from this node.

The packed tables encode down-sets and incomparable sets. The lemmas
below check the table entries and the update rules in the kernel.
-/

namespace SixTags
open Finset

abbrev Face := Finset (Fin 6)
abbrev Family := Finset Face

def marked (F : Family) : Family :=
  F.filter fun M => (M.filter fun i => ∀ N ∈ F, M.erase i ⊆ N → N = M).Nonempty

def rename (σ : Equiv.Perm (Fin 6)) (F : Family) : Family :=
  F.image fun M => M.map σ.toEmbedding

def solved (F : Family) : Prop :=
  ∃ U : Family, (∀ T ∈ U, ∀ M ∈ F, ∃ N ∈ F, M ∩ T ⊆ N ∧ N ⊆ T) ∧
    F.card + U.card ≤ 10 + (F.filter fun M => ∃ T ∈ U, ∃ V ∈ U, T ∩ V = M).card

end SixTags

namespace SixTags
def all64 : Nat := 0xffffffffffffffff
def chunk (data x : Nat) := (data >>> (x * 64)) &&& all64
def down (x : Nat) := chunk 0xffffffffffffffff5555555555555555333333333333333311111111111111110f0f0f0f0f0f0f0f05050505050505050303030303030303010101010101010100ff00ff00ff00ff005500550055005500330033003300330011001100110011000f000f000f000f0005000500050005000300030003000300010001000100010000ffff0000ffff00005555000055550000333300003333000011110000111100000f0f00000f0f000005050000050500000303000003030000010100000101000000ff000000ff0000005500000055000000330000003300000011000000110000000f0000000f00000005000000050000000300000003000000010000000100000000ffffffff000000005555555500000000333333330000000011111111000000000f0f0f0f0000000005050505000000000303030300000000010101010000000000ff00ff00000000005500550000000000330033000000000011001100000000000f000f000000000005000500000000000300030000000000010001000000000000ffff0000000000005555000000000000333300000000000011110000000000000f0f00000000000005050000000000000303000000000000010100000000000000ff000000000000005500000000000000330000000000000011000000000000000f000000000000000500000000000000030000000000000001 x
def inc (x : Nat) := chunk 0x2aaaaaaaaaaaaaaa4ccccccccccccccc0eeeeeeeeeeeeeee70f0f0f0f0f0f0f032fafafafafafafa54fcfcfcfcfcfcfc00fefefefefefefe7f00ff00ff00ff003f2affaaffaaffaa5f4cffccffccffcc0f0effeeffeeffee7770fff0fff0fff03332fffafffafffa5554fffcfffcfffc0000fffefffefffe7fff0000ffff00003fff2aaaffffaaaa5fff4cccffffcccc0fff0eeeffffeeee77ff70f0fffff0f033ff32fafffffafa55ff54fcfffffcfc00ff00fefffffefe7f7f7f00ffffff003f3f3f2affffffaa5f5f5f4cffffffcc0f0f0f0effffffee77777770fffffff033333332fffffffa55555554fffffffc00000000fffffffe7fffffff000000003fffffff2aaaaaaa5fffffff4ccccccc0fffffff0eeeeeee77ffffff70f0f0f033ffffff32fafafa55ffffff54fcfcfc00ffffff00fefefe7f7fffff7f00ff003f3fffff3f2affaa5f5fffff5f4cffcc0f0fffff0f0effee7777ffff7770fff03333ffff3332fffa5555ffff5554fffc0000ffff0000fffe7fff7fff7fff00003fff3fff3fff2aaa5fff5fff5fff4ccc0fff0fff0fff0eee77ff77ff77ff70f033ff33ff33ff32fa55ff55ff55ff54fc00ff00ff00ff00fe7f7f7f7f7f7f7f003f3f3f3f3f3f3f2a5f5f5f5f5f5f5f4c0f0f0f0f0f0f0f0e7777777777777770333333333333333255555555555555540000000000000000 x
def upStep (w : Nat) :=
  ((w &&& 0x5555555555555555) <<< 1) |||
  ((w &&& 0x3333333333333333) <<< 2) |||
  ((w &&& 0xf0f0f0f0f0f0f0f) <<< 4) |||
  ((w &&& 0xff00ff00ff00ff) <<< 8) |||
  ((w &&& 0xffff0000ffff) <<< 16) |||
  ((w &&& 0xffffffff) <<< 32)
def moved (w lo hi both k : Nat) :=
  ((w &&& lo) <<< k) ||| ((w &&& hi) >>> k) ||| (w &&& both)
def symm (s t : Nat) : Bool :=
  (Nat.ble (moved s 0x2222222222222222 0x4444444444444444 0x9999999999999999 1) t) &&
  (Nat.ble (moved s 0xa0a0a0a0a0a0a0a 0x5050505050505050 0xa5a5a5a5a5a5a5a5 3) t) &&
  (Nat.ble (moved s 0xaa00aa00aa00aa 0x5500550055005500 0xaa55aa55aa55aa55 7) t) &&
  (Nat.ble (moved s 0xaaaa0000aaaa 0x5555000055550000 0xaaaa5555aaaa5555 15) t) &&
  (Nat.ble (moved s 0xaaaaaaaa 0x5555555500000000 0xaaaaaaaa55555555 31) t) &&
  (Nat.ble (moved s 0xc0c0c0c0c0c0c0c 0x3030303030303030 0xc3c3c3c3c3c3c3c3 2) t) &&
  (Nat.ble (moved s 0xcc00cc00cc00cc 0x3300330033003300 0xcc33cc33cc33cc33 6) t) &&
  (Nat.ble (moved s 0xcccc0000cccc 0x3333000033330000 0xcccc3333cccc3333 14) t) &&
  (Nat.ble (moved s 0xcccccccc 0x3333333300000000 0xcccccccc33333333 30) t) &&
  (Nat.ble (moved s 0xf000f000f000f0 0xf000f000f000f00 0xf00ff00ff00ff00f 4) t) &&
  (Nat.ble (moved s 0xf0f00000f0f0 0xf0f00000f0f0000 0xf0f00f0ff0f00f0f 12) t) &&
  (Nat.ble (moved s 0xf0f0f0f0 0xf0f0f0f00000000 0xf0f0f0f00f0f0f0f 28) t) &&
  (Nat.ble (moved s 0xff000000ff00 0xff000000ff0000 0xff0000ffff0000ff 8) t) &&
  (Nat.ble (moved s 0xff00ff00 0xff00ff00000000 0xff00ff0000ff00ff 24) t) &&
  (Nat.ble (moved s 0xffff0000 0xffff00000000 0xffff00000000ffff 16) t)
def strip : Nat → Nat → Nat
 | 0, w => w
 | k+1, w => strip k (w &&& (w-1))

def passes (s r d p : Nat) : Bool :=
  strip 10 (s ||| r) != 0 &&
  strip 5 ((s &&& upStep p) ||| (r &&& upStep d)) != 0 &&
  symm s (s ||| r)

def wins : List Nat := [77709367272669736, 78272034066923520, 78272308940111880, 78272308940636160, 78274507666096128, 78274645165342728, 78274645165867008, 78274645366669320, 78274679726407680, 1452455135207768192, 1459773759478579200, 1612359069703088256, 1612359070239950976, 1612394254075168896, 1614655366451167232]

def dfs : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, s,r,d,p => !passes s r d p || wins.contains s
  | k+1, s,r,d,p =>
    let b := 1 <<< k
    if r &&& b == 0 then dfs k s r d p else
    !passes s r d p ||
     (dfs k s (r ^^^ b) d p &&
      dfs k (s ||| b) (r &&& inc k) (d &&& (all64 ^^^ down k))
        ((p &&& (all64 ^^^ down k)) ||| d))

end SixTags

namespace SixTags
open Finset

private theorem rename_mem (σ : Equiv.Perm (Fin 6)) {F : Family} {M : Face}
    (h : M ∈ F) : M.map σ.toEmbedding ∈ rename σ F :=
  mem_image.mpr ⟨M, h, rfl⟩

private theorem rename_card (σ : Equiv.Perm (Fin 6)) (F : Family) :
    (rename σ F).card = F.card :=
  card_image_of_injective _ (map_injective σ.toEmbedding)

private theorem rename_trans (σ τ : Equiv.Perm (Fin 6)) (F : Family) :
    rename τ (rename σ F) = rename (σ.trans τ) F := by
  simp only [rename, image_image, Function.comp_def, map_map]
  rfl

private theorem rename_anti (σ : Equiv.Perm (Fin 6)) {F : Family}
    (ha : IsAntichain (· ⊆ ·) (F : Set Face)) :
    IsAntichain (· ⊆ ·) (rename σ F : Set Face) := by
  intro A hA B hB hne hs
  obtain ⟨M, hM, rfl⟩ := mem_image.mp hA
  obtain ⟨N, hN, rfl⟩ := mem_image.mp hB
  exact hne (congrArg (map σ.toEmbedding) (ha.eq hM hN (map_subset_map.mp hs)))

/-- The witness for a private deletion is transported by the permutation. -/
private theorem rename_marked (σ : Equiv.Perm (Fin 6)) (F : Family) :
    (marked F).card ≤ (marked (rename σ F)).card := by
  refine card_le_card_of_injOn (map σ.toEmbedding) ?_ (map_injective _).injOn
  intro M hM
  obtain ⟨hm, i, hi⟩ := mem_filter.mp hM
  obtain ⟨him, unique⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨rename_mem σ hm, σ.toEmbedding i, mem_filter.mpr
    ⟨mem_map.mpr ⟨i, him, rfl⟩, ?_⟩⟩
  intro N hN sub
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hN
  rw [← map_erase] at sub
  exact congrArg (map σ.toEmbedding) (unique A hA (map_subset_map.mp sub))

/-- Transport the list of tags and each pair witnessing a recovered word. -/
theorem rename_solved (σ : Equiv.Perm (Fin 6)) {F : Family} (h : solved F) :
    solved (rename σ F) := by
  obtain ⟨U, htag, hcnt⟩ := h
  refine ⟨rename σ U, ?_, ?_⟩
  · intro T ht M hm
    obtain ⟨A, hA, rfl⟩ := mem_image.mp ht
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hm
    obtain ⟨N, hN, hn, hs⟩ := htag A hA B hB
    refine ⟨N.map σ.toEmbedding, rename_mem σ hN, ?_, map_subset_map.mpr hs⟩
    rw [← map_inter]
    exact map_subset_map.mpr hn
  · rw [rename_card, rename_card]
    refine hcnt.trans (Nat.add_le_add_left ?_ 10)
    refine card_le_card_of_injOn (map σ.toEmbedding) ?_ (map_injective _).injOn
    intro M hM
    obtain ⟨hm, T, ht, V, hv, he⟩ := mem_filter.mp hM
    refine mem_filter.mpr ⟨rename_mem σ hm, T.map σ.toEmbedding, rename_mem σ ht,
      V.map σ.toEmbedding, rename_mem σ hv, ?_⟩
    rw [← map_inter, he]

/-- It suffices to check a highest-scoring member of each permutation orbit. -/
theorem via_max (score : Family → ℕ)
    (core : ∀ F : Family, IsAntichain (· ⊆ ·) (F : Set Face) → 10 < F.card →
      6 ≤ (marked F).card → (∀ σ, score (rename σ F) ≤ score F) → solved F)
    (F : Family) (ha : IsAntichain (· ⊆ ·) (F : Set Face))
    (hf : 10 < F.card) (hb : 6 ≤ (marked F).card) : solved F := by
  obtain ⟨σ, _, hmax⟩ := exists_max_image (univ : Finset (Equiv.Perm (Fin 6)))
    (fun σ => score (rename σ F)) univ_nonempty
  have hs : solved (rename σ F) := by
    refine core _ (rename_anti σ ha) (by rwa [rename_card]) (hb.trans (rename_marked σ F)) ?_
    intro τ
    rw [rename_trans]
    exact hmax _ (mem_univ _)
  have he := rename_solved σ.symm hs
  rw [rename_trans, Equiv.self_trans_symm] at he
  change solved (F.image (fun M => M.map (Function.Embedding.refl (Fin 6)))) at he
  simpa only [map_refl, image_id'] using he

end SixTags

namespace SixTags

/-- The remaining families after the six-letter search, with the original
letters indexed from zero. Each has eleven members. -/
def finals : List Family :=
  [ {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2, 5}, {1, 3, 5}, {2, 3, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}},
    {{0, 1, 4}, {0, 2, 4}, {1, 2, 4}, {0, 3, 4}, {2, 3, 4}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}},
    {{0, 1}, {0, 2, 4}, {0, 3, 4}, {2, 3, 4}, {1, 2, 5}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}},
    {{0, 1, 4}, {0, 2, 4}, {0, 3, 4}, {2, 3, 4}, {1, 2, 5}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}},
    {{0, 1, 4}, {0, 2, 4}, {1, 2, 4}, {1, 2, 5}, {0, 3, 5}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}},
    {{0, 1}, {1, 3, 4}, {0, 2, 5}, {1, 2, 5}, {0, 3, 5}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}},
    {{0, 1, 4}, {1, 3, 4}, {0, 2, 5}, {1, 2, 5}, {0, 3, 5}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}},
    {{0, 1}, {2, 3, 4}, {0, 2, 5}, {1, 2, 5}, {0, 3, 5}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}},
    {{2, 3, 4}, {0, 1, 5}, {0, 2, 5}, {1, 2, 5}, {0, 3, 5}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}},
    {{0, 1, 2}, {1, 2, 3}, {1, 2, 4}, {0, 3, 4}, {1, 2, 5}, {0, 1, 3, 5}, {0, 2, 3, 5}, {0, 1, 4, 5}, {0, 2, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}},
    {{1, 2, 3}, {0, 1, 4}, {0, 2, 4}, {0, 3, 4}, {0, 1, 2, 5}, {0, 1, 3, 5}, {0, 2, 3, 5}, {0, 4, 5}, {1, 2, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}},
    {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 1, 4}, {0, 1, 5}, {1, 2, 3, 5}, {0, 2, 4, 5}, {1, 2, 4, 5}, {0, 3, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}},
    {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3, 4}, {0, 1, 5}, {1, 2, 3, 5}, {0, 2, 4, 5}, {1, 2, 4, 5}, {0, 3, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}},
    {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3, 5}, {1, 2, 3, 5}, {0, 2, 4, 5}, {1, 2, 4, 5}, {0, 3, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}},
    {{1, 2, 3, 4}, {0, 1, 2, 5}, {0, 1, 3, 5}, {0, 2, 3, 5}, {1, 2, 3, 5}, {0, 1, 4, 5}, {0, 2, 4, 5}, {1, 2, 4, 5}, {0, 3, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}} ]

/- Explicit witnesses for each family. Kernel reduction checks both the
covering property and the number of pairwise intersections recovered. -/
set_option maxHeartbeats 1000000 in
theorem finals_ok : ∀ F ∈ finals, solved F := by
  intro F hF
  simp only [finals, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨{{1, 2, 3, 5}, {1, 2, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 4}, {0, 2, 3, 4}, {0, 1, 4, 5}, {1, 2, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 2, 3, 4}, {1, 2, 3, 5}, {0, 1, 2, 4, 5}, {2, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 2, 3, 4}, {1, 2, 3, 5}, {0, 1, 2, 4, 5}, {2, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 4}, {1, 2, 3, 5}, {1, 2, 4, 5}, {0, 1, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 5}, {0, 1, 3, 5}, {0, 2, 3, 5}, {1, 2, 3, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 2, 3, 5}, {1, 2, 3, 5}, {0, 2, 4, 5}, {0, 1, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 5}, {0, 1, 3, 5}, {0, 2, 3, 5}, {1, 2, 3, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 5}, {0, 1, 3, 5}, {0, 2, 3, 5}, {1, 2, 3, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 3, 5}, {0, 1, 2, 4, 5}, {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5}, {1, 2, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 3, 5}, {0, 1, 2, 4, 5}, {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5}, {1, 2, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 4, 5}, {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5}, {1, 2, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 4, 5}, {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5}, {1, 2, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 3, 5}, {0, 1, 2, 4, 5}, {0, 2, 3, 4, 5}, {1, 2, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 3, 5}, {0, 1, 2, 4, 5}, {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5}}, ?_⟩
    decide +kernel

end SixTags

namespace SixTags
open Finset

/-- Subtracting one preserves every bit above a set bit. -/
private theorem preserve_above {w i j : ℕ} (hi : w.testBit i) (hij : i < j) :
    (w - 1).testBit j = w.testBit j := by
  have hn : w % (2^j) ≠ 0 := by
    intro he
    have h := Nat.testBit_mod_two_pow w j i
    simp only [he, Nat.zero_testBit, hij, decide_true, hi, Bool.and_self, Bool.false_eq_true] at h
  have hd : (w-1) / (2^j) = w / (2^j) := by
    have h := Nat.div_add_mod w (2^j)
    have hlt := Nat.mod_lt w (show 0 < 2^j by positivity)
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (w / 2^j)]
      omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hd]

/-- At most one represented bit disappears in a single step of strip. -/
theorem strip_nonzero {α : Type*} (idx : α → ℕ) (hinj : Function.Injective idx)
    (S : Finset α) (w k : ℕ) (hits : ∀ a ∈ S, w.testBit (idx a)) (sz : k < S.card) :
    strip k w ≠ 0 := by
  classical
  induction k generalizing S w with
  | zero =>
      obtain ⟨a, ha⟩ := card_pos.mp sz
      have h := hits a ha
      rw [strip]
      intro he
      simp only [he, Nat.zero_testBit, Bool.false_eq_true] at h
  | succ k ih =>
      obtain ⟨a, ha, hmin⟩ := S.exists_min_image idx (card_pos.mp (by omega))
      rw [strip]
      refine ih (S.erase a) _ ?_ ?_
      · intro b hb
        obtain ⟨hne, hmem⟩ := mem_erase.mp hb
        have hlt := lt_of_le_of_ne (hmin b hmem) (fun h => hne (hinj h.symm))
        rw [Nat.testBit_and, preserve_above (hits a ha) hlt, hits b hmem]
        rfl
      · rw [card_erase_of_mem ha]
        omega

end SixTags

namespace SixTags
open Finset

/-- Both words and families are represented by bit sets. -/
def pack {α : Type*} (idx : α → ℕ) (s : Finset α) :=
  s.fold (fun x y : ℕ => x ||| y) 0 (fun a => (2 : ℕ) ^ idx a)

def key (A : Face) := pack Fin.val A
def score (F : Family) := pack key F

private theorem pack_spec {α : Type*} (idx : α → ℕ) (s : Finset α) (i : ℕ) :
    (pack idx s).testBit i ↔ ∃ a ∈ s, idx a = i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [pack, fold_empty, Nat.zero_testBit, Bool.false_eq_true, notMem_empty,
      false_and, exists_false]
  | @insert a s ha ih =>
    rw [pack,fold_insert ha,Nat.testBit_or,Nat.testBit_two_pow]
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    change idx a = i ∨ (pack idx s).testBit i ↔ _
    rw [ih]
    simp only [mem_insert, exists_eq_or_imp]

private theorem key_spec (A : Face) (i : Fin 6) : (key A).testBit i.val ↔ i ∈ A := by
  rw [key,pack_spec]
  exact ⟨fun ⟨x,hx,e⟩ => Fin.ext e ▸ hx,fun hi => ⟨i,hi,rfl⟩⟩

private theorem key_lt (A : Face) : key A < 64 := by
  change key A < 2 ^ 6
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro e
  rw [key,pack_spec] at e
  obtain ⟨x,_,rfl⟩ := e
  omega

private theorem key_inj : Function.Injective key := by
  intro A B eq
  ext i
  rw [← key_spec,← key_spec,eq]

private theorem score_spec (F : Family) (M : Face) : (score F).testBit (key M) ↔ M ∈ F := by
  rw [score,pack_spec]
  exact ⟨fun ⟨N,hN,e⟩ => key_inj e ▸ hN,fun h => ⟨M,h,rfl⟩⟩

private theorem score_inj : Function.Injective score := by
  intro F G eq
  ext M
  rw [← score_spec,← score_spec,eq]

private theorem all_spec (A : Face) : all64.testBit (key A) := by
  change Nat.testBit (2^64-1) (key A)
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (key_lt A)

private theorem subset_of_bits {A B : Face} (e : key A &&& key B = key A) : A ⊆ B := by
  intro i hi
  have h := (key_spec A i).mpr hi
  apply (key_spec B i).mp
  have t := congrArg (fun x : ℕ => x.testBit i.val) e
  simpa only [Nat.testBit_and, h, Bool.true_and] using t

set_option maxHeartbeats 1500000 in
private theorem tables : ∀ i j : Fin 64,
    (i.val &&& j.val ≠ i.val → (down j.val).testBit i.val = false) ∧
    (i.val &&& j.val ≠ i.val → j.val &&& i.val ≠ j.val → (inc j.val).testBit i.val) := by
  decide +kernel

private theorem keep_down {A B : Face} (h : ¬ A ⊆ B) :
    (all64 ^^^ down (key B)).testBit (key A) := by
  have hb := (tables ⟨_,key_lt A⟩ ⟨_,key_lt B⟩).1 (fun e => h (subset_of_bits e))
  rw [Nat.testBit_xor,all_spec,hb]
  rfl

private theorem keep_inc {A B : Face} (ab : ¬ A ⊆ B) (ba : ¬ B ⊆ A) :
    (inc (key B)).testBit (key A) :=
  (tables ⟨_,key_lt A⟩ ⟨_,key_lt B⟩).2
    (fun e => ab (subset_of_bits e)) (fun e => ba (subset_of_bits e))

private theorem key_erase {A : Face} {i : Fin 6} (hi : i ∈ A) :
    key (A.erase i) = key A ^^^ 2^i.val := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases hn : n < 6
  · let j : Fin 6 := ⟨n,hn⟩
    change (key (A.erase i)).testBit j.val = ((key A).testBit j.val ^^ decide (i.val = j.val))
    by_cases h : i = j
    · subst i
      apply Bool.eq_iff_iff.mpr; simp only [key_spec, mem_erase, ne_eq, not_true_eq_false, hi, and_true,
          decide_true, Bool.bne_true, Bool.not_eq_eq_eq_not, Bool.not_true, false_iff, Bool.not_eq_false]
    have hn' : i.val ≠ j.val := fun e => h (Fin.ext e)
    apply Bool.eq_iff_iff.mpr; simp only [key_spec, mem_erase, ne_eq, Ne.symm h, not_false_eq_true, true_and,
        hn', decide_false, Bool.bne_false]
  have low : 64 ≤ 2^n := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ n))
  rw [Nat.testBit_lt_two_pow ((key_lt _).trans_le low),
      Nat.testBit_lt_two_pow ((key_lt _).trans_le low)]
  simp only [show i.val ≠ n by omega, decide_false, bne_self_eq_false]

private theorem up_table : ∀ i : Fin 6, ∀ n : Fin 64,
    n.val.testBit i.val → (upStep (2^(n.val ^^^ 2^i.val))).testBit n.val := by
  decide +kernel

private theorem up_hit {A : Face} {i : Fin 6} {w : ℕ}
    (hi : i ∈ A) (hit : w.testBit (key (A.erase i))) : (upStep w).testBit (key A) := by
  rw [key_erase hi] at hit
  have h := up_table i ⟨_,key_lt A⟩ ((key_spec A i).mpr hi)
  have imp (j : ℕ) (hj : Nat.testBit (2^(key A ^^^ 2^i.val)) j) : w.testBit j := by
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at hj
    exact hj ▸ hit
  simp only [upStep,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,
    Bool.or_eq_true,Bool.and_eq_true] at h ⊢
  rcases h with h | h <;> first | exact .inr ⟨h.1,imp _ h.2.1,h.2.2⟩ | skip
  rcases h with h | h <;> first | exact .inl (.inr ⟨h.1,imp _ h.2.1,h.2.2⟩) | skip
  rcases h with h | h <;> first | exact .inl (.inl (.inr ⟨h.1,imp _ h.2.1,h.2.2⟩)) | skip
  rcases h with h | h <;> first | exact .inl (.inl (.inl (.inr ⟨h.1,imp _ h.2.1,h.2.2⟩))) | skip
  rcases h with h | h
  · exact .inl (.inl (.inl (.inl (.inl ⟨h.1,imp _ h.2.1,h.2.2⟩))))
  · exact .inl (.inl (.inl (.inl (.inr ⟨h.1,imp _ h.2.1,h.2.2⟩))))

set_option maxHeartbeats 1000000 in
private theorem wins_eq : wins = finals.map score := by decide +kernel


def Low (F : Family) (s : ℕ) := ∀ n, s.testBit n → ∃ A ∈ F, key A = n
def High (F : Family) (t : ℕ) := ∀ A ∈ F, t.testBit (key A)

theorem high_score {F : Family} {t : ℕ} (high : High F t) : score F ≤ t := by
  apply Nat.le_of_testBit
  intro n hn
  obtain ⟨A,ha,rfl⟩ := (pack_spec _ _ _).mp hn
  exact high A ha

end SixTags

namespace SixTags
open Finset

private abbrev Fits (i j : Fin 6) (x y : ℕ) :=
  y < 64 ∧ ∀ z : Fin 6, y.testBit z.val = x.testBit (Equiv.swap i j z).val

private abbrev ShiftSpec (i j : Fin 6) (lo hi both k : ℕ) :=
  ∀ n : Fin 64,
    (lo.testBit n.val → Fits i j n.val (n.val + k)) ∧
    (hi.testBit n.val → Fits i j n.val (n.val - k)) ∧
    (both.testBit n.val → Fits i j n.val n.val)

private theorem fits_key {i j : Fin 6} {A : Face} {y : ℕ} (e : Fits i j (key A) y) :
    key (A.map (Equiv.swap i j).toEmbedding) = y := by
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : n < 6
  · let z : Fin 6 := ⟨n, hn⟩
    change (key _).testBit z.val = y.testBit z.val
    rw [e.2 z]
    apply Bool.eq_iff_iff.mpr
    rw [key_spec, key_spec, mem_map_equiv, Equiv.symm_swap]
  have low : 64 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ n)
  rw [Nat.testBit_lt_two_pow ((key_lt _).trans_le low), Nat.testBit_lt_two_pow (e.1.trans_le low)]

private theorem check_move {F : Family} {s t : ℕ} (low : Low F s) (high : High F t)
    (best : ∀ σ, score (rename σ F) ≤ score F) (i j : Fin 6) {lo hi both k : ℕ}
    (spec : ShiftSpec i j lo hi both k) : Nat.ble (moved s lo hi both k) t := by
  rw [Nat.ble_eq]
  refine le_trans ?_ ((best (Equiv.swap i j)).trans (high_score high))
  apply Nat.le_of_testBit
  intro n hn
  have found {A : Face} (ha : A ∈ F) (eq : Fits i j (key A) n) :
      (score (rename (Equiv.swap i j) F)).testBit n := by
    rw [← fits_key eq, score_spec]
    exact mem_image.mpr ⟨A, ha, rfl⟩
  simp only [moved, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hn
  rcases hn with (⟨ge, hs, bit⟩ | ⟨hs, bit⟩) | ⟨hs, bit⟩
  · obtain ⟨A, ha, e⟩ := low _ hs
    rw [← e] at bit
    apply found ha
    have hh : Fits i j (key A) (key A + k) := (spec ⟨_,key_lt A⟩).1 bit
    rwa [show key A + k = n by omega] at hh
  · obtain ⟨A, ha, e⟩ := low _ hs
    rw [← e] at bit
    apply found ha
    have hh : Fits i j (key A) (key A - k) := (spec ⟨_,key_lt A⟩).2.1 bit
    rwa [show key A - k = n by omega] at hh
  · obtain ⟨A, ha, rfl⟩ := low _ hs
    exact found ha ((spec ⟨_,key_lt A⟩).2.2 bit)

set_option maxHeartbeats 1500000 in
theorem symmetry {F : Family} {s t : ℕ} (low : Low F s) (high : High F t)
    (best : ∀ σ, score (rename σ F) ≤ score F) : symm s t := by
  simp only [symm, Bool.and_eq_true]
  repeat' apply And.intro
  · exact check_move low high best 0 1 (by decide +kernel)
  · exact check_move low high best 0 2 (by decide +kernel)
  · exact check_move low high best 0 3 (by decide +kernel)
  · exact check_move low high best 0 4 (by decide +kernel)
  · exact check_move low high best 0 5 (by decide +kernel)
  · exact check_move low high best 1 2 (by decide +kernel)
  · exact check_move low high best 1 3 (by decide +kernel)
  · exact check_move low high best 1 4 (by decide +kernel)
  · exact check_move low high best 1 5 (by decide +kernel)
  · exact check_move low high best 2 3 (by decide +kernel)
  · exact check_move low high best 2 4 (by decide +kernel)
  · exact check_move low high best 2 5 (by decide +kernel)
  · exact check_move low high best 3 4 (by decide +kernel)
  · exact check_move low high best 3 5 (by decide +kernel)
  · exact check_move low high best 4 5 (by decide +kernel)

end SixTags

namespace SixTags

/-- At a candidate bit, accepted subtrees for inclusion and exclusion
suffice even if the current node itself fails an early test. -/
private theorem certify_fork (k s r d p : Nat) (hr : (r &&& (1 <<< k) == 0) = false)
    (left : dfs k s (r ^^^ (1 <<< k)) d p = true)
    (right : dfs k (s ||| (1 <<< k)) (r &&& inc k) (d &&& (all64 ^^^ down k))
      ((p &&& (all64 ^^^ down k)) ||| d) = true) :
    dfs (k+1) s r d p = true := by
  simp only [dfs, hr, Bool.false_eq_true, if_false, left, right, Bool.and_self, Bool.or_true]

private theorem certify_skip (k s r d p : Nat) (hr : (r &&& (1 <<< k) == 0) = true)
    (next : dfs k s r d p = true) : dfs (k+1) s r d p = true := by
  rw [dfs]
  simp only [hr, if_true, next]

section

/- Each block starts from an explicit state to limit memory use during
kernel reduction. The equations above check that these states belong to
the search starting at the empty family. -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_1 :
    dfs 56 0 0xffffffffffffff all64 all64 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_2 :
    dfs 52 0x100000000000000 0xefefefefefefe 0xfefefefefefefefe all64 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_3 :
    dfs 44 0x110000000000000 0xeeefeeefeee 0xfeeefeeefeeefeee 0xfffefffefffefffe = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_4 :
    dfs 44 0x110100000000000 0xeeefeeeeeee 0xfeeeeeeefeeeeeee 0xfffefeeefffefeee = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_5 :
    dfs 44 0x114000000000000 0xeeafeeafeea 0xfeeafeeafeeafeea 0xfffefffefffefffe = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_6 :
    dfs 42 0x114100000000000 0x2eafeeaeeea 0xfeeaeeeafeeaeeea 0xfffefeeefffefeee = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_7 :
    dfs 42 0x114140000000000 0x2eafeeaeaea 0xfeeaeaeafeeaeaea 0xfffefeeafffefeea = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_8 :
    dfs 49 0x116000000000000 0xfee8fee8fee8 0xfee8fee8fee8fee8 0xfffefffefffefffe = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_9 :
    dfs 51 0x1000000000000000 0x6eeeeeeeeeeee 0xeeeeeeeeeeeeeeee all64 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_10 :
    dfs 51 0x1008000000000000 0xeee0eee0eee0 0xeee0eee0eee0eee0 0xfffefffefffefffe = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_11 :
    dfs 57 0x1400000000000000 0xeaeaeaeaeaeaea 0xeaeaeaeaeaeaeaea 0xfefefefefefefefe = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_12 :
    dfs 57 0x1600000000000000 0xe8e8e8e8e8e8e8 0xe8e8e8e8e8e8e8e8 0xfefefefefefefefe = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_13 :
    dfs 62 0x4000000000000000 0x2aaaaaaaaaaaaaaa 0xaaaaaaaaaaaaaaaa all64 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
/-- Complete six-letter search from an unrestricted initial state. -/
theorem certified : dfs 64 0 all64 all64 all64 = true :=
  certify_fork 63 0 all64 all64 all64 (by decide +kernel)
    (certify_fork 62 0 0x7fffffffffffffff all64 all64 (by decide +kernel)
      (certify_fork 61 0 0x3fffffffffffffff all64 all64 (by decide +kernel)
        (certify_fork 60 0 0x1fffffffffffffff all64 all64 (by decide +kernel)
          (certify_fork 59 0 0xfffffffffffffff all64 all64 (by decide +kernel)
            (certify_fork 58 0 0x7ffffffffffffff all64 all64 (by decide +kernel)
              (certify_fork 57 0 0x3ffffffffffffff all64 all64 (by decide +kernel)
                (certify_fork 56 0 0x1ffffffffffffff all64 all64 (by decide +kernel)
                  checked_1
                  (certify_fork 55 0x100000000000000 0xfefefefefefefe 0xfefefefefefefefe all64 (by decide +kernel)
                    (certify_fork 54 0x100000000000000 0x7efefefefefefe 0xfefefefefefefefe all64 (by decide +kernel)
                      (certify_fork 53 0x100000000000000 0x3efefefefefefe 0xfefefefefefefefe all64 (by decide +kernel)
                        (certify_fork 52 0x100000000000000 0x1efefefefefefe 0xfefefefefefefefe all64 (by decide +kernel)
                          checked_2
                          (certify_fork 51 0x110000000000000 0xefeeefeeefeee 0xfeeefeeefeeefeee 0xfffefffefffefffe (by decide +kernel)
                            (certify_fork 50 0x110000000000000 0x6feeefeeefeee 0xfeeefeeefeeefeee 0xfffefffefffefffe (by decide +kernel)
                              (certify_fork 49 0x110000000000000 0x2feeefeeefeee 0xfeeefeeefeeefeee 0xfffefffefffefffe (by decide +kernel)
                                (certify_skip 48 0x110000000000000 0xfeeefeeefeee 0xfeeefeeefeeefeee 0xfffefffefffefffe (by decide +kernel)
                                  (certify_fork 47 0x110000000000000 0xfeeefeeefeee 0xfeeefeeefeeefeee 0xfffefffefffefffe (by decide +kernel)
                                    (certify_fork 46 0x110000000000000 0x7eeefeeefeee 0xfeeefeeefeeefeee 0xfffefffefffefffe (by decide +kernel)
                                      (certify_fork 45 0x110000000000000 0x3eeefeeefeee 0xfeeefeeefeeefeee 0xfffefffefffefffe (by decide +kernel)
                                        (certify_fork 44 0x110000000000000 0x1eeefeeefeee 0xfeeefeeefeeefeee 0xfffefffefffefffe (by decide +kernel)
                                          checked_3
                                          checked_4)
                                        (by decide +kernel))
                                      (by decide +kernel))
                                    (by decide +kernel)))
                                (by decide +kernel))
                              (certify_fork 49 0x114000000000000 0x2feeafeeafeea 0xfeeafeeafeeafeea 0xfffefffefffefffe (by decide +kernel)
                                (certify_skip 48 0x114000000000000 0xfeeafeeafeea 0xfeeafeeafeeafeea 0xfffefffefffefffe (by decide +kernel)
                                  (certify_fork 47 0x114000000000000 0xfeeafeeafeea 0xfeeafeeafeeafeea 0xfffefffefffefffe (by decide +kernel)
                                    (certify_fork 46 0x114000000000000 0x7eeafeeafeea 0xfeeafeeafeeafeea 0xfffefffefffefffe (by decide +kernel)
                                      (certify_fork 45 0x114000000000000 0x3eeafeeafeea 0xfeeafeeafeeafeea 0xfffefffefffefffe (by decide +kernel)
                                        (certify_fork 44 0x114000000000000 0x1eeafeeafeea 0xfeeafeeafeeafeea 0xfffefffefffefffe (by decide +kernel)
                                          checked_5
                                          (certify_fork 43 0x114100000000000 0xeeafeeaeeea 0xfeeaeeeafeeaeeea 0xfffefeeefffefeee (by decide +kernel)
                                            (certify_fork 42 0x114100000000000 0x6eafeeaeeea 0xfeeaeeeafeeaeeea 0xfffefeeefffefeee (by decide +kernel)
                                              checked_6
                                              checked_7)
                                            (by decide +kernel)))
                                        (by decide +kernel))
                                      (by decide +kernel))
                                    (by decide +kernel)))
                                checked_8))
                            (by decide +kernel)))
                        (by decide +kernel))
                      (by decide +kernel))
                    (by decide +kernel)))
                (by decide +kernel))
              (by decide +kernel))
            (by decide +kernel))
          (certify_fork 59 0x1000000000000000 0xeeeeeeeeeeeeeee 0xeeeeeeeeeeeeeeee all64 (by decide +kernel)
            (certify_fork 58 0x1000000000000000 0x6eeeeeeeeeeeeee 0xeeeeeeeeeeeeeeee all64 (by decide +kernel)
              (certify_fork 57 0x1000000000000000 0x2eeeeeeeeeeeeee 0xeeeeeeeeeeeeeeee all64 (by decide +kernel)
                (certify_skip 56 0x1000000000000000 0xeeeeeeeeeeeeee 0xeeeeeeeeeeeeeeee all64 (by decide +kernel)
                  (certify_fork 55 0x1000000000000000 0xeeeeeeeeeeeeee 0xeeeeeeeeeeeeeeee all64 (by decide +kernel)
                    (certify_fork 54 0x1000000000000000 0x6eeeeeeeeeeeee 0xeeeeeeeeeeeeeeee all64 (by decide +kernel)
                      (certify_fork 53 0x1000000000000000 0x2eeeeeeeeeeeee 0xeeeeeeeeeeeeeeee all64 (by decide +kernel)
                        (certify_skip 52 0x1000000000000000 0xeeeeeeeeeeeee 0xeeeeeeeeeeeeeeee all64 (by decide +kernel)
                          (certify_fork 51 0x1000000000000000 0xeeeeeeeeeeeee 0xeeeeeeeeeeeeeeee all64 (by decide +kernel)
                            checked_9
                            checked_10))
                        (by decide +kernel))
                      (by decide +kernel))
                    (by decide +kernel)))
                (by decide +kernel))
              (certify_fork 57 0x1400000000000000 0x2eaeaeaeaeaeaea 0xeaeaeaeaeaeaeaea 0xfefefefefefefefe (by decide +kernel)
                checked_11
                checked_12))
            (by decide +kernel)))
        (by decide +kernel))
      checked_13)
    (by decide +kernel)
end
end SixTags

namespace SixTags
open Finset

/-- At stage k the chosen words s belong to F. Every other member
must be in the remaining mask r at an index below k. A private deletion
of a chosen member is still allowed by p (at most one covering word
seen so far). A private deletion of any other member is allowed by d
(no covering word seen so far). -/
private structure State (F : Family) (k s r d p : ℕ) : Prop where
  low : Low F s
  rest : ∀ M ∈ F, ¬ s.testBit (key M) → r.testBit (key M) ∧ key M < k
  privateHit : ∀ M ∈ F, ∀ i ∈ M, (∀ N ∈ F, M.erase i ⊆ N → N = M) →
    (if s.testBit (key M) then p else d).testBit (key (M.erase i))

variable {F : Family} {k s r d p : ℕ}

private theorem initial (F : Family) : State F 64 0 all64 all64 all64 := by
  constructor
  · intro n hn
    simp only [Nat.zero_testBit, Bool.false_eq_true] at hn
  · exact fun M _ _ => ⟨all_spec M,key_lt M⟩
  · intro M _ i _ _
    rw [ite_self]
    exact all_spec _

private theorem State.high (h : State F k s r d p) : High F (s ||| r) := by
  intro M hm
  rw [Nat.testBit_or,Bool.or_eq_true]
  by_cases sel : s.testBit (key M)
  · exact .inl sel
  exact .inr (h.rest M hm sel).1

private theorem State.markedHit (h : State F k s r d p) :
    High (marked F) ((s &&& upStep p) ||| (r &&& upStep d)) := by
  intro M hm
  obtain ⟨hM,i,hi⟩ := mem_filter.mp hm
  obtain ⟨him,unique⟩ := mem_filter.mp hi
  have hit := h.privateHit M hM i him unique
  simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
  by_cases sel : s.testBit (key M)
  · rw [if_pos sel] at hit
    exact .inl ⟨sel,up_hit him hit⟩
  rw [if_neg sel] at hit
  exact .inr ⟨(h.rest M hM sel).1,up_hit him hit⟩

private theorem State.exclusion (h : State F (k+1) s r d p)
    (out : ∀ M ∈ F, ¬ s.testBit (key M) → key M ≠ k) (t : ℕ)
    (pres : ∀ i < k, r.testBit i → t.testBit i) : State F k s t d p := by
  refine ⟨h.low,?_,h.privateHit⟩
  intro M hm sel
  obtain ⟨hr,hi⟩ := h.rest M hm sel
  have ne := out M hm sel
  exact ⟨pres _ (by omega) hr,by omega⟩

private theorem State.inclusion (h : State F (k+1) s r d p)
    (ha : IsAntichain (· ⊆ ·) (F : Set Face))
    {A : Face} (hA : A ∈ F) (e : key A = k) (fresh : ¬ s.testBit (key A)) :
    State F k (s ||| (1 <<< k)) (r &&& inc k) (d &&& (all64 ^^^ down k))
      ((p &&& (all64 ^^^ down k)) ||| d) := by
  subst k
  have bit (j : ℕ) : (s ||| (1 <<< key A)).testBit j ↔ s.testBit j ∨ key A = j := by
    rw [Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq]
  constructor
  · intro j hj
    rcases (bit j).mp hj with hs|eq
    · exact h.low j hs
    exact ⟨A,hA,eq⟩
  · intro M hm sel
    obtain ⟨ns,ne⟩ := not_or.mp (mt (bit _).mpr sel)
    have diff : A ≠ M := fun eq => ne (congrArg key eq)
    obtain ⟨hr,lt⟩ := h.rest M hm ns
    have ok := keep_inc (A:=M) (B:=A)
      (fun a => diff (ha.eq hm hA a).symm) (fun a => diff (ha.eq hA hm a))
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨⟨hr,ok⟩,by omega⟩
  intro M hm i hi unique
  have old := h.privateHit M hm i hi unique
  by_cases eq : A = M
  · subst M
    rw [if_neg fresh] at old
    rw [if_pos ((bit _).mpr (.inr rfl)),Nat.testBit_or,Bool.or_eq_true]
    exact .inr old
  have keep := keep_down (A:=M.erase i) (B:=A) fun sub => eq (unique A hA sub)
  have ne : key A ≠ key M := fun ek => eq (key_inj ek)
  by_cases hs : s.testBit (key M)
  · rw [if_pos hs] at old
    rw [if_pos ((bit _).mpr (.inl hs)),Nat.testBit_or,Bool.or_eq_true]
    exact .inl (by rw [Nat.testBit_and,Bool.and_eq_true]; exact ⟨old,keep⟩)
  rw [if_neg hs] at old
  have neg := mt (bit (key M)).mp (not_or.mpr ⟨hs,ne⟩)
  rw [if_neg neg,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨old,keep⟩

private theorem State.finished (h : State F 0 s r d p) : score F = s := by
  apply Nat.le_antisymm
  · apply high_score
    intro M hm
    by_contra miss
    exact (Nat.not_lt_zero _) (h.rest M hm miss).2
  apply Nat.le_of_testBit
  intro i hi
  obtain ⟨M,hm,rfl⟩ := h.low i hi
  exact (score_spec _ _).mpr hm

private theorem State.passes_ok (h : State F k s r d p) (hf : 10 < F.card)
    (hb : 6 ≤ (marked F).card) (best : ∀ σ, score (rename σ F) ≤ score F) :
    passes s r d p := by
  have many := strip_nonzero key key_inj F _ 10 h.high hf
  have enough := strip_nonzero key key_inj (marked F) _ 5 h.markedHit hb
  simp only [passes,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨many,enough⟩,symmetry h.low h.high best⟩

private theorem search_sound (ha : IsAntichain (· ⊆ ·) (F : Set Face))
    (hf : 10 < F.card) (hb : 6 ≤ (marked F).card)
    (best : ∀ σ, score (rename σ F) ≤ score F)
    (h : State F k s r d p) (ok : dfs k s r d p) : score F ∈ wins := by
  induction k generalizing s r d p with
  | zero =>
    rw [h.finished]
    simpa only [dfs,h.passes_ok hf hb best,Bool.not_true,Bool.false_or,
      List.contains_iff_mem] using ok
  | succ k ih =>
    rw [dfs] at ok
    split at ok
    · rename_i gone
      refine ih (h.exclusion ?_ r (fun _ _ hp => hp)) ok
      intro M hm sel eq
      have hit := (h.rest M hm sel).1
      rw [eq] at hit
      have z := beq_iff_eq.mp gone
      have bad := congrArg (fun w : ℕ => w.testBit k) z
      simp only [Nat.one_shiftLeft, Nat.testBit_and, hit, Nat.testBit_two_pow_self,
          Bool.and_self, Nat.zero_testBit, Bool.true_eq_false] at bad
    simp only [h.passes_ok hf hb best,Bool.not_true,Bool.false_or,Bool.and_eq_true] at ok
    by_cases pick : ∃ A ∈ F, ¬ s.testBit (key A) ∧ key A = k
    · obtain ⟨A,hA,fresh,e⟩ := pick
      exact ih (h.inclusion ha hA e fresh) ok.2
    refine ih (h.exclusion (fun M hm hs e => pick ⟨M,hm,hs,e⟩) _ ?_) ok.1
    intro i hi hit
    simp only [Nat.one_shiftLeft, Nat.testBit_xor, hit, ne_eq, Ne.symm (ne_of_lt hi),
        not_false_eq_true, Nat.testBit_two_pow_of_ne, Bool.bne_false]

theorem six (F : Family) (ha : IsAntichain (· ⊆ ·) (F : Set Face))
    (hf : 10 < F.card) (hb : 6 ≤ (marked F).card) : solved F := by
  refine via_max score ?_ F ha hf hb
  intro G ag fg bg best
  have listed := search_sound ag fg bg best (initial G) certified
  rw [wins_eq] at listed
  obtain ⟨K,hK,eq⟩ := List.mem_map.mp listed
  exact score_inj eq ▸ finals_ok K hK

end SixTags

open Finset in
theorem OMA.solution : OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2_H1_R1.H2 := by
  intro m hm h6 h7 F priv B w anti big _ more _
  by_cases eq : m = 5
  · subst m
    apply SixTags.six F anti big
    change 10 < (SixTags.marked F).card + 5 at more
    omega
  have pickM (M : Finset (Fin (m+1))) : ∃ i : Fin (m+1), M ∈ B → i ∈ priv M := by
    by_cases h : M ∈ B
    · obtain ⟨i,hi⟩ := (mem_filter.mp h).2
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  let lab M := Classical.choose (pickM M)
  have ok : PrivateTags.labelsOk F B lab :=
    ⟨filter_subset _ _,fun M hM => mem_filter.mp (Classical.choose_spec (pickM M) hM)⟩
  exact PrivateTags.large_case (n := m+1) (by omega) F B lab anti ok more big

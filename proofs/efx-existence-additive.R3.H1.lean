import OMAReductions.R_efx_existence_additive_R3
import Mathlib

/-!
Complete EFX with private bonuses and common least goods

Take any positive finite number of agents, any finite number of goods and
nonnegative real additive valuations. Suppose every subset of goods either
has the core structure below or contains a good that every agent values
weakly least in that subset.

In a core, each agent has a nonnegative low value and a high value at least
as large. Each good is worth the low or the high to that agent, except that
a bonus above the high is allowed if all other agents value it at their own
lows. The levels may depend on the subset.

Under these assumptions there is an allocation of all goods such that no
agent envies another after removal of any one good from the other's bundle
that the observing agent values positively.

Scope

This proves H1 of efx-existence-additive.R3. It settles neither H2 nor
the unrestricted additive EFX conjecture.

Credit

Jin and Tao (2025), On Pareto-Optimal and Fair Allocations with Personalized
Bi-Valued Utilities, prove EFX existence for positive personalized bivalued
utilities in Theorem 3. Byrka, Malinka and Ponitka (2025), Probing EFX via PMMS:
(Non-)Existence Results in Discrete Fair Division, state EFX existence for
personalized bivalued valuations in Theorem 2. The proof here uses neither
paper’s algorithm.
Plaut and Roughgarden (2020), Almost Envy-Freeness with General Valuations,
Section 6, use envy cycles and insertion into unenvied bundles to prove EFX
for additive valuations with identical rankings. The common least good step
uses their insertion argument. The Lean rotation proof comes from
@qixingyiguan's efx-existence-additive.R2.H2.R1, which also supplies the
basis for the insertion and ownership arguments.
No priority is claimed.

Outline

Peel off common least goods until the remaining set is a core.
For each good that anyone values above their low, assign it to such an agent.
Balance the counts by minimizing their sum of squares and breaking ties by weight.
Use reachability in the transfer graph to adjust the costs of growing bundles.
Choose sizes greedily, retain goods maximizing private bonuses, then fill the gaps.
Compare normalized scores and private bonuses separately and restore the original units.
Reinsert each peeled good in reverse order into a bundle that nobody envies.
-/

namespace PersonalizedEFX

open OMA.S_efx_existence_additive Finset

def Core {n m : ℕ} (v : Fin n → Fin m → ℝ) (S : Finset (Fin m)) : Prop :=
  ∃ b a : Fin n → ℝ, (∀ i, 0 ≤ b i ∧ b i ≤ a i) ∧
    (∀ i, ∀ g ∈ S, v i g = b i ∨ a i ≤ v i g) ∧
    ∀ i, ∀ g ∈ S, a i < v i g → ∀ j, j ≠ i → v j g = b j

def Family {n m : ℕ} (v : Fin n → Fin m → ℝ) : Prop :=
  ∀ S : Finset (Fin m), Core v S ∨ ∃ g ∈ S, ∀ i, ∀ x ∈ S, v i g ≤ v i x

variable {n m : ℕ} {S : Finset (Fin m)} {E : Fin n → Fin m → Prop}
  {B C : Fin n → Finset (Fin m)}

def Pack (S : Finset (Fin m)) (B : Fin n → Finset (Fin m)) : Prop :=
  (∀ i, B i ⊆ S) ∧ ∀ i j g, g ∈ B i → g ∈ B j → i = j

def Covers (S : Finset (Fin m)) (B : Fin n → Finset (Fin m)) : Prop :=
  ∀ g ∈ S, ∃ i, g ∈ B i

def Plan (S : Finset (Fin m)) (E : Fin n → Fin m → Prop) (B : Fin n → Finset (Fin m)) :
    Prop :=
  Pack S B ∧ (∀ i, ∀ g ∈ B i, E i g) ∧ ∀ i, ∀ g ∈ S, E i g → ∃ j, g ∈ B j

lemma plan_exists (S : Finset (Fin m)) (E : Fin n → Fin m → Prop) :
    ∃ B, Plan S E B := by
  classical
  let B := fun i => S.filter fun g => ∃ h : ∃ j, E j g, h.choose = i
  refine ⟨B, ⟨fun i => filter_subset _ _, ?_⟩, ?_, ?_⟩
  · intro i j g hi hj
    obtain ⟨h,hi⟩ := (mem_filter.mp hi).2
    obtain ⟨k,hj⟩ := (mem_filter.mp hj).2
    exact hi.symm.trans hj
  · intro i g hi
    obtain ⟨h,rfl⟩ := (mem_filter.mp hi).2
    exact h.choose_spec
  · intro i g hg he
    have h : ∃ j, E j g := ⟨i, he⟩
    exact ⟨h.choose, mem_filter.mpr ⟨hg, h, rfl⟩⟩

lemma move (hc : Plan S E C) {j k : Fin n} (ne : j ≠ k)
    {g : Fin m} (hg : g ∈ C k) (he : E j g) :
    ∃ D, Plan S E D ∧ (∀ l, l ≠ j → l ≠ k → D l = C l) ∧
      ∀ l, (D l).card + (if l = k then 1 else 0) =
        (C l).card + (if l = j then 1 else 0) := by
  let D := fun l => if l = j then insert g (C l) else (C l).erase g
  have mem (l x) : x ∈ D l ↔ (x = g ∧ l = j) ∨ (x ≠ g ∧ x ∈ C l) := by
    by_cases hl : l = j <;> by_cases hx : x = g <;> simp [D,hl,hx]
  have out (l) (h : l ≠ k) : g ∉ C l := fun hh => h (hc.1.2 _ _ _ hh hg)
  refine ⟨D, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro l x hx
    rcases (mem l x).mp hx with ⟨rfl,_⟩ | ⟨_,h⟩
    · exact hc.1.1 _ hg
    · exact hc.1.1 _ h
  · intro a b x ha hb
    rcases (mem a x).mp ha with ⟨e,p⟩ | ⟨e,p⟩ <;>
      rcases (mem b x).mp hb with ⟨f,q⟩ | ⟨f,q⟩
    · exact p.trans q.symm
    · exact (f e).elim
    · exact (e f).elim
    · exact hc.1.2 _ _ _ p q
  · intro l x hx
    rcases (mem l x).mp hx with ⟨rfl,rfl⟩ | ⟨_,h⟩
    · exact he
    · exact hc.2.1 _ _ h
  · intro i x hx hi
    by_cases e : x = g
    · exact ⟨j,(mem _ _).mpr (Or.inl ⟨e,rfl⟩)⟩
    obtain ⟨l,hl⟩ := hc.2.2 i x hx hi
    exact ⟨l,(mem _ _).mpr (Or.inr ⟨e,hl⟩)⟩
  · intro l a b
    simp [D,a,erase_eq_of_notMem (out l b)]
  · intro l
    by_cases a : l = j
    · subst l
      simp [D,ne,card_insert_of_notMem (out j ne)]
    by_cases b : l = k
    · subst l
      simp [D,a,card_erase_add_one hg]
    simp [D,a,b,erase_eq_of_notMem (out l b)]

def Edge (E : Fin n → Fin m → Prop) (B : Fin n → Finset (Fin m)) (j k : Fin n) : Prop :=
  ∃ g ∈ B k, E j g

def Path (E : Fin n → Fin m → Prop) (B : Fin n → Finset (Fin m)) (i j : Fin n) : Prop :=
  ∀ P : Fin n → Prop, P i → (∀ x y, P x → Edge E B x y → P y) → P j

lemma Path.trans {i j k : Fin n} (h : Path E B i j) (t : Path E B j k) : Path E B i k :=
  fun P p f => t P (h P p f) f

lemma Edge.path {i j : Fin n} (h : Edge E B i j) : Path E B i j :=
  fun _ p f => f _ _ p h

lemma transfer (hb : Plan S E B) {i j : Fin n} (hp : Path E B i j) :
    ∃ C, Plan S E C ∧ ∀ l, (C l).card + (if l = j then 1 else 0) =
      (B l).card + (if l = i then 1 else 0) := by
  let good := fun (P : Fin n → Prop) => ∀ t, P t → ∃ C, Plan S E C ∧
    (∀ l, (C l).card + (if l = t then 1 else 0) =
      (B l).card + (if l = i then 1 else 0)) ∧ ∀ l, ¬P l → C l = B l
  have hi : good (fun t => i = t) := by
    intro t h
    change i = t at h
    subst t
    exact ⟨B,hb,fun _ => rfl,fun _ _ => rfl⟩
  have step : ∀ x y, (∃ P, good P ∧ P x) → Edge E B x y → ∃ P, good P ∧ P y := by
    rintro x y ⟨P,hP,hx⟩ ⟨g,hg,he⟩
    by_cases hy : P y
    · exact ⟨P,hP,hy⟩
    have ne : x ≠ y := by rintro rfl; contradiction
    obtain ⟨C,hc,sz,same⟩ := hP x hx
    rw [← same _ hy] at hg
    obtain ⟨D,hd,fix,count⟩ := move hc ne hg he
    refine ⟨fun t => P t ∨ t = y, ?_, Or.inr rfl⟩
    intro t ht
    change P t ∨ t = y at ht
    rcases ht with h | h
    · obtain ⟨F,hf,a,b⟩ := hP t h
      exact ⟨F,hf,a,fun l hl => b l (fun u => hl (Or.inl u))⟩
    · subst t
      refine ⟨D,hd,fun l => ?_,fun l hl => ?_⟩
      · have := sz l
        have := count l
        omega
      · have a : ¬P l := fun u => hl (Or.inl u)
        have b : l ≠ y := fun e => hl (Or.inr e)
        exact (fix l (by rintro rfl; contradiction) b).trans (same _ a)
  obtain ⟨P,hP,hj⟩ := hp (fun t => ∃ P, good P ∧ P t) ⟨_,hi,rfl⟩ step
  obtain ⟨C,hc,h,_⟩ := hP j hj
  exact ⟨C,hc,h⟩

lemma single_sum {α : Type} [AddCommMonoid α] (i : Fin n) (a : α) :
    (∑ l, if l = i then a else 0) = a := by
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp
  · intro l _ ne
    simp [ne]

lemma change_sum {i j : Fin n} (ne : i ≠ j)
    (hc : ∀ l, (C l).card + (if l = j then 1 else 0) =
      (B l).card + (if l = i then 1 else 0))
    (f : Fin n → ℝ → ℝ) :
    (∑ l, f l (C l).card) - (∑ l, f l (B l).card) =
      (f i (((B i).card : ℝ) + 1) - f i (B i).card) +
      (f j (((B j).card : ℝ) - 1) - f j (B j).card) := by
  have ei : ((C i).card : ℝ) = (B i).card + 1 := by
    exact_mod_cast (show (C i).card = (B i).card + 1 by simpa [ne] using hc i)
  have ej : ((C j).card : ℝ) = (B j).card - 1 := by
    apply eq_sub_of_add_eq
    exact_mod_cast (show (C j).card + 1 = (B j).card by simpa [ne.symm] using hc j)
  rw [← sum_sub_distrib]
  let d := fun l => f l (C l).card - f l (B l).card
  have eq : ∑ l, d l = ∑ l, ((if l = i then d i else 0) + (if l = j then d j else 0)) := by
    apply sum_congr rfl
    intro l _
    by_cases a : l = i
    · subst l
      simp [ne]
    by_cases b : l = j
    · subst l
      simp [ne.symm]
    have e : (C l).card = (B l).card := by simpa [a,b] using hc l
    simp [d,a,b,e]
  change ∑ l, d l = _
  rw [eq, sum_add_distrib,single_sum,single_sum]
  simp only [d,ei,ej]

def Balanced (E : Fin n → Fin m → Prop) (B : Fin n → Finset (Fin m)) (r : Fin n → ℝ) :
    Prop :=
  ∀ i j, Path E B i j → (B j).card ≤ (B i).card + 1 ∧
    ((B j).card = (B i).card + 1 → r i ≤ r j)

lemma balanced_plan (S : Finset (Fin m)) (E : Fin n → Fin m → Prop) (r : Fin n → ℝ) :
    ∃ B, Plan S E B ∧ Balanced E B r := by
  classical
  let L := univ.filter (Plan S E)
  let q := fun B : Fin n → Finset (Fin m) => ∑ i, ((B i).card : ℝ)^2
  let w := fun B : Fin n → Finset (Fin m) => ∑ i, r i * (B i).card
  obtain ⟨A,ha⟩ := plan_exists S E
  obtain ⟨D,hd,hmin⟩ := exists_min_image L q ⟨A,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  obtain ⟨B,hb,hmax⟩ := exists_max_image (L.filter fun B => q B = q D) w
    ⟨D,mem_filter.mpr ⟨hd,rfl⟩⟩
  obtain ⟨hl,eq⟩ := mem_filter.mp hb
  have ok := (mem_filter.mp hl).2
  refine ⟨B,ok,?_⟩
  intro i j h
  by_cases e : i = j
  · subst j
    exact ⟨by omega,fun _ => le_rfl⟩
  obtain ⟨C,hc,sz⟩ := transfer ok h
  have cl : C ∈ L := mem_filter.mpr ⟨mem_univ _,hc⟩
  have low : q B ≤ q C := eq.trans_le (hmin C cl)
  have dq : q C - q B = 2 * (((B i).card : ℝ) + 1 - (B j).card) := by
    exact (change_sum e sz (fun _ x => x^2)).trans (by ring)
  constructor
  · have : ((B j).card : ℝ) ≤ (B i).card + 1 := by linarith
    exact_mod_cast this
  · intro he
    have a : ((B j).card : ℝ) = (B i).card + 1 := by exact_mod_cast he
    rw [a] at dq
    have tie : q C = q D := by linarith
    have hi := hmax C (mem_filter.mpr ⟨cl,tie⟩)
    have dw : w C - w B = r i - r j :=
      (change_sum e sz (fun l x => r l * x)).trans (by ring)
    linarith

lemma offsets {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (hb : Balanced E B r) :
    ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ r i ∧ ((B i).card = 0 → s i = 0)) ∧
      ∀ i j, Edge E B i j →
        (B j).card * r i + s i ≤ (B i).card * r i + s j := by
  classical
  let P := fun j => univ.filter fun i => Path E B i j ∧ (B j).card = (B i).card + 1
  have aux (j) : ∃ x : ℝ, 0 ≤ x ∧ (∀ i ∈ P j, r i ≤ x) ∧
      (x = 0 ∨ ∃ i ∈ P j, x = r i) := by
    by_cases h : (P j).Nonempty
    · obtain ⟨i,hi,hm⟩ := exists_max_image _ r h
      exact ⟨r i,hr i,hm,Or.inr ⟨i,hi,rfl⟩⟩
    · exact ⟨0,le_rfl,fun i hi => (h ⟨i,hi⟩).elim,Or.inl rfl⟩
  choose s hp upper att using aux
  have bound (i) : s i ≤ r i ∧ ((B i).card = 0 → s i = 0) := by
    rcases att i with h | ⟨k,hk,h⟩
    · exact ⟨h.trans_le (hr i),fun _ => h⟩
    obtain ⟨p,e⟩ := (mem_filter.mp hk).2
    exact ⟨h.trans_le ((hb k i p).2 e),by omega⟩
  refine ⟨s,fun i => ⟨hp i,bound i⟩,?_⟩
  intro i j edge
  have path := edge.path
  have le := (hb i j path).1
  rcases lt_trichotomy (B j).card (B i).card with lt | eq | gt
  · have a : ((B j).card : ℝ) + 1 ≤ (B i).card := by
      exact_mod_cast (show (B j).card + 1 ≤ (B i).card from lt)
    have u := mul_le_mul_of_nonneg_right a (hr i)
    rw [add_mul,one_mul] at u
    linarith [(bound i).1, hp j]
  · rw [eq]
    apply add_le_add_right
    rcases att i with h | ⟨k,hk,h⟩
    · exact h.trans_le (hp j)
    obtain ⟨p,e⟩ := (mem_filter.mp hk).2
    exact h.trans_le (upper j k (mem_filter.mpr ⟨mem_univ _,p.trans path,eq.trans e⟩))
  · have e : (B j).card = (B i).card + 1 := by omega
    have z : s i = 0 := by
      rcases att i with h | ⟨k,hk,h⟩
      · exact h
      obtain ⟨p,t⟩ := (mem_filter.mp hk).2
      have := (hb k j (p.trans path)).1
      omega
    have h := upper j i (mem_filter.mpr ⟨mem_univ _,path,e⟩)
    rw [z,e,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith

noncomputable def cost (h : ℕ) (s : ℝ) (d : ℕ) : ℝ := d + if h ≤ d then s else 0

lemma sizes (hn : 0 < n) (h : Fin n → ℕ) (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (M : ℕ) :
    ∃ d : Fin n → ℕ, (∑ i, d i) = M ∧
      ∀ i j, (d j : ℝ) ≤ cost (h i) (s i) (d i) + 1 ∧
        (h j < d j → (d j : ℝ) + s j ≤ cost (h i) (s i) (d i) + 1) := by
  have base (i) (k : ℕ) : (k : ℝ) ≤ cost (h i) (s i) k := by
    unfold cost
    exact le_add_of_nonneg_right (by split; exact hs i; exact le_rfl)
  induction M with
  | zero =>
    refine ⟨fun _ => 0, by simp, fun i j => ⟨?_,by simp⟩⟩
    exact (base i 0).trans (le_add_of_nonneg_right zero_le_one)
  | succ M ih =>
    obtain ⟨d,total,inv⟩ := ih
    obtain ⟨k,_,least⟩ := exists_min_image univ (fun i => cost (h i) (s i) (d i))
      ⟨⟨0,hn⟩,mem_univ _⟩
    let e := fun i => d i + if i = k then 1 else 0
    refine ⟨e,by simp only [e,sum_add_distrib,total,single_sum],?_⟩
    intro i j
    have grow : cost (h i) (s i) (d i) ≤ cost (h i) (s i) (e i) := by
      have hi : d i ≤ e i := Nat.le_add_right _ _
      unfold cost
      apply add_le_add (Nat.cast_le.mpr hi)
      by_cases hle : h i ≤ d i
      · rw [if_pos hle, if_pos (hle.trans hi)]
      · rw [if_neg hle]
        split
        · exact hs i
        · exact le_rfl
    by_cases a : j = k
    · subst j
      have low := (least i (mem_univ _)).trans grow
      have ek : e k = d k + 1 := by simp [e]
      rw [ek, Nat.cast_add, Nat.cast_one]
      refine ⟨add_le_add_left ((base k _).trans low) _,?_⟩
      intro lt
      have hk : h k ≤ d k := by omega
      rw [cost, if_pos hk] at low
      linarith
    · rw [show e j = d j by simp [e,a]]
      exact ⟨(inv i j).1.trans (add_le_add_left grow _),
        fun ht => ((inv i j).2 ht).trans (add_le_add_left grow _)⟩

lemma total_pack (hc : Pack S C) :
    (univ.biUnion C).card = ∑ i, (C i).card ∧ univ.biUnion C ⊆ S := by
  constructor
  · apply card_biUnion
    intro i _ j _ ne
    exact disjoint_left.mpr fun g hi hj => ne (hc.2 i j g hi hj)
  · intro g hg
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hg
    exact hc.1 i hi

lemma fill (hb : Pack S B) (d : Fin n → ℕ) (hd : ∑ i, d i = S.card)
    (hle : ∀ i, (B i).card ≤ d i) :
    ∃ C, Pack S C ∧ Covers S C ∧ (∀ i, (C i).card = d i) ∧ ∀ i, B i ⊆ C i := by
  classical
  let ok := fun C => Pack S C ∧ (∀ i, (C i).card ≤ d i) ∧ ∀ i, B i ⊆ C i
  obtain ⟨C,hc,best⟩ := exists_max_image (univ.filter ok)
    (fun C => ∑ i, (C i).card) ⟨B,mem_filter.mpr
      ⟨mem_univ _,hb,hle,fun _ => Subset.rfl⟩⟩
  obtain ⟨pk,le,sub⟩ := (mem_filter.mp hc).2
  obtain ⟨count,small⟩ := total_pack pk
  have eq (i) : (C i).card = d i := by
    by_contra h
    have lt := lt_of_le_of_ne (le i) h
    have less : (univ.biUnion C).card < S.card := by
      rw [count,← hd]
      exact sum_lt_sum (fun j _ => le j) ⟨i,mem_univ _,lt⟩
    obtain ⟨g,hg,hout⟩ := exists_mem_notMem_of_card_lt_card less
    have out (j) : g ∉ C j := fun h => hout (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)
    let F := fun j => if j = i then insert g (C j) else C j
    have mem (j x) : x ∈ F j ↔ (j = i ∧ x = g) ∨ x ∈ C j := by
      by_cases a : j = i <;> simp [F,a]
    have up (j) : C j ⊆ F j := fun x hx => (mem j x).mpr (Or.inr hx)
    have larger : (C i).card < (F i).card := by simp [F,card_insert_of_notMem (out i)]
    have yes : ok F := by
      refine ⟨⟨?_,?_⟩,?_,fun j => (sub j).trans (up j)⟩
      · intro j x hx
        rcases (mem _ _).mp hx with ⟨_,rfl⟩ | hh
        · exact hg
        · exact pk.1 _ hh
      · intro j k x hj hk
        rcases (mem j x).mp hj with ⟨a,rfl⟩ | p
        · rcases (mem k _).mp hk with ⟨b,_⟩ | q
          · exact a.trans b.symm
          · exact (out _ q).elim
        rcases (mem k x).mp hk with ⟨_,rfl⟩ | q
        · exact (out _ p).elim
        · exact pk.2 _ _ _ p q
      · intro j
        by_cases a : j = i
        · subst j
          simpa [F,card_insert_of_notMem (out i)] using (show (C i).card + 1 ≤ d i from lt)
        · simpa [F,a] using le j
    exact (best F (mem_filter.mpr ⟨mem_univ _,yes⟩)).not_gt
      (sum_lt_sum (fun j _ => card_le_card (up j)) ⟨i,mem_univ _,larger⟩)
  have allS : univ.biUnion C = S := eq_of_subset_of_card_le small (by rw [count]; simp [eq,hd])
  refine ⟨C,pk,?_,eq,sub⟩
  intro g hg
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (show g ∈ univ.biUnion C by rwa [allS])
  exact ⟨i,hi⟩

open scoped Classical

noncomputable def hits (E : Fin n → Fin m → Prop) (i : Fin n) (T : Finset (Fin m)) : ℕ :=
  (T.filter (E i)).card

noncomputable def score (E : Fin n → Fin m → Prop) (r : Fin n → ℝ)
    (i : Fin n) (T : Finset (Fin m)) : ℝ :=
  T.card + hits E i T * r i

lemma compare_scores {r s : Fin n → ℝ} {d : Fin n → ℕ}
    (hr : ∀ i, 0 ≤ r i) (hb : Plan S E B) (bal : Balanced E B r)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ r i ∧ ((B i).card = 0 → s i = 0))
    (edge : ∀ i j, Edge E B i j → (B j).card * r i + s i ≤ (B i).card * r i + s j)
    (hd : ∀ i j, (d j : ℝ) ≤ cost (B i).card (s i) (d i) + 1 ∧
      ((B j).card < d j → (d j : ℝ) + s j ≤ cost (B i).card (s i) (d i) + 1))
    (hc : Pack S C) (sz : ∀ i, (C i).card = d i)
    (keep : ∀ i, (B i).card ≤ d i → B i ⊆ C i)
    (own : ∀ i, min (B i).card (d i) ≤ hits E i (C i))
    (i j : Fin n) (g : Fin m) (hg : g ∈ C j) :
    score E r i ((C j).erase g) ≤ score E r i (C i) := by
  let T := (C j).erase g
  have ct : T.card + 1 = d j := (card_erase_add_one hg).trans (sz j)
  have creal : (T.card : ℝ) + 1 = d j := by exact_mod_cast ct
  change score E r i T ≤ _
  unfold score
  rw [sz i]
  by_cases small : d j ≤ min (B i).card (d i) + 1
  · have size : T.card ≤ min (B i).card (d i) := by omega
    have high : hits E i T ≤ hits E i (C i) :=
      (card_filter_le _ _).trans (size.trans (own i))
    exact add_le_add (Nat.cast_le.mpr (size.trans (min_le_right _ _)))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr high) (hr i))
  have full (l)
      (t : (B l).card ≤ min (B i).card (d i) + 1) : (B l).card ≤ d l := by
    by_contra! bad
    have u := (hd l j).1
    rw [cost,if_neg (not_le.mpr bad),add_zero] at u
    have z : d j ≤ d l + 1 := by exact_mod_cast u
    omega
  have fi : (B i).card ≤ d i := by
    by_contra! bad
    have u := (hd i j).1
    rw [cost,if_neg (not_le.mpr bad),add_zero] at u
    have z : d j ≤ d i + 1 := by exact_mod_cast u
    omega
  rw [min_eq_left fi] at small
  have bonus : (B i).card * r i ≤ hits E i (C i) * r i := by
    apply mul_le_mul_of_nonneg_right _ (hr i)
    exact Nat.cast_le.mpr (by simpa [min_eq_left fi] using own i)
  have sub : T.filter (E i) ⊆ B j := by
    intro x hx
    obtain ⟨ht,he⟩ := mem_filter.mp hx
    have hxj : x ∈ C j := (mem_erase.mp ht).2
    obtain ⟨k,hk⟩ := hb.2.2 i x (hc.1 _ hxj) he
    have bound := (bal i k (Edge.path ⟨x,hk,he⟩)).1
    have fk := full k (by omega)
    have e := hc.2 k j x (keep k fk hk) hxj
    exact e ▸ hk
  by_cases pos : (T.filter (E i)).Nonempty
  · obtain ⟨x,hx⟩ := pos
    have e : Edge E B i j := ⟨x,sub hx,(mem_filter.mp hx).2⟩
    have bound := (bal i j e.path).1
    have u := (hd i j).2 (by omega)
    rw [cost,if_pos fi] at u
    have high : hits E i T ≤ (B j).card := card_le_card sub
    have v := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr high : (hits E i T : ℝ) ≤ _) (hr i)
    linarith [edge i j e]
  · have zero : hits E i T = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
    have u := (hd i j).1
    rw [cost,if_pos fi] at u
    have a : s i ≤ (B i).card * r i := by
      by_cases z : (B i).card = 0
      · simp [z,(hs i).2.2 z]
      have one : (1 : ℝ) ≤ (B i).card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
      exact (hs i).2.1.trans (le_mul_of_one_le_left (hr i) one)
    rw [zero,Nat.cast_zero,zero_mul]
    linarith

lemma take_subset {X : Finset (Fin m)} {k : ℕ} (h : k ≤ X.card) :
    ∃ A ⊆ X, A.card = k := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,card_empty⟩
  | succ k ih =>
    obtain ⟨A,ha,eq⟩ := ih (by omega)
    obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card (show A.card < X.card by omega)
    refine ⟨insert x A,?_,by rw [card_insert_of_notMem out,eq]⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | hya
    · exact hx
    · exact ha hya

lemma best_subset (X : Finset (Fin m)) (k : ℕ) (hk : k ≤ X.card) (w : Fin m → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    ∃ A : Finset (Fin m), A ⊆ X ∧ A.card = k ∧
      ∀ T : Finset (Fin m), T ⊆ X → T.card ≤ k → (∑ x ∈ T, w x) ≤ ∑ x ∈ A, w x := by
  have extend (T : Finset (Fin m)) (ht : T ⊆ X) (le : T.card ≤ k) :
      ∃ U : Finset (Fin m), U ⊆ X ∧ U.card = k ∧ T ⊆ U := by
    have enough : k - T.card ≤ (X \ T).card := by
      rw [card_sdiff_of_subset ht]
      omega
    obtain ⟨V,hv,eq⟩ := take_subset enough
    have dj : Disjoint T V := disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (hv hy)).2 hx
    refine ⟨T ∪ V,?_,?_,fun x hx => mem_union.mpr (Or.inl hx)⟩
    · intro x hx
      rcases mem_union.mp hx with e | e
      · exact ht e
      · exact (mem_sdiff.mp (hv e)).1
    rw [card_union_of_disjoint dj,eq]
    omega
  obtain ⟨D,sub,eq,_⟩ := extend ∅ (empty_subset _) (by simp)
  obtain ⟨A,ha,best⟩ := exists_max_image (X.powersetCard k) (fun T => ∑ x ∈ T, w x)
    ⟨D,mem_powersetCard.mpr ⟨sub,eq⟩⟩
  refine ⟨A,(mem_powersetCard.mp ha).1,(mem_powersetCard.mp ha).2,?_⟩
  intro T ht le
  obtain ⟨U,hu,eq,inc⟩ := extend T ht le
  exact (sum_le_sum_of_subset_of_nonneg inc (fun x _ _ => hw x)).trans
    (best U (mem_powersetCard.mpr ⟨hu,eq⟩))

lemma normalized (hn : 0 < n) (S : Finset (Fin m)) (E : Fin n → Fin m → Prop)
    (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) (w : Fin n → Fin m → ℝ)
    (hw : ∀ i x, 0 ≤ w i x)
    (privateHigh : ∀ i, ∀ x ∈ S, 0 < w i x → E i x ∧ ∀ j, E j x → j = i) :
    ∃ C, Pack S C ∧ Covers S C ∧ ∀ i j g, g ∈ C j →
      score E r i ((C j).erase g) ≤ score E r i (C i) ∧
      (∑ x ∈ (C j).erase g, w i x) ≤ ∑ x ∈ C i, w i x := by
  obtain ⟨B,hb,bal⟩ := balanced_plan S E r
  obtain ⟨s,hs,edge⟩ := offsets hr bal
  obtain ⟨d,total,hd⟩ := sizes hn (fun i => (B i).card) s (fun i => (hs i).1) S.card
  choose A sub num best using fun i =>
    best_subset (B i) _ (min_le_left (B i).card (d i)) (w i) (hw i)
  have ha : Pack S A := ⟨fun i => (sub i).trans (hb.1.1 i),
    fun i j g hi hj => hb.1.2 i j g (sub i hi) (sub j hj)⟩
  obtain ⟨C,hc,cov,sz,incl⟩ := fill ha d total
    (fun i => (num i).trans_le (min_le_right _ _))
  have keep (i) (h : (B i).card ≤ d i) : B i ⊆ C i := by
    have e : A i = B i := eq_of_subset_of_card_le (sub i) (by rw [num,min_eq_left h])
    exact e ▸ incl i
  have own (i) : min (B i).card (d i) ≤ hits E i (C i) := by
    rw [← num i]
    exact card_le_card (show A i ⊆ (C i).filter (E i) from fun x hx =>
      mem_filter.mpr ⟨incl i hx,hb.2.1 i x (sub i hx)⟩)
  refine ⟨C,hc,cov,?_⟩
  intro i j g hg
  refine ⟨compare_scores hr hb bal hs edge hd hc sz keep own i j g hg,?_⟩
  let T := (C j).erase g
  have subT : T.filter (fun x => 0 < w i x) ⊆ B i := by
    intro x hx
    obtain ⟨ht,pos⟩ := mem_filter.mp hx
    have xs := hc.1 j (mem_erase.mp ht).2
    obtain ⟨e,uniq⟩ := privateHigh i x xs pos
    obtain ⟨k,hk⟩ := hb.2.2 i x xs e
    have eq := uniq k (hb.2.1 k x hk)
    exact eq ▸ hk
  have lim : (T.filter (fun x => 0 < w i x)).card ≤ min (B i).card (d i) := by
    apply le_min (card_le_card subT)
    by_cases hi : (B i).card ≤ d i
    · exact (card_le_card subT).trans hi
    have u := (hd i j).1
    rw [cost,if_neg hi,add_zero] at u
    have z : d j ≤ d i + 1 := by exact_mod_cast u
    have ct : T.card + 1 = d j := (card_erase_add_one hg).trans (sz j)
    exact (card_filter_le _ _).trans (by omega)
  have eq : (∑ x ∈ T, w i x) = ∑ x ∈ T.filter (fun x => 0 < w i x), w i x := by
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    split
    · rfl
    next h => exact le_antisymm (le_of_not_gt h) (hw i x)
  exact eq.trans_le ((best i _ subT lim).trans
    (sum_le_sum_of_subset_of_nonneg (incl i) (fun x _ _ => hw i x)))

def Fair (v : Fin n → Fin m → ℝ) (B : Fin n → Finset (Fin m)) : Prop :=
  ∀ i j g, g ∈ B j → (∑ x ∈ B j, v i x) ≤ (∑ x ∈ B i, v i x) + v i g

def Solution (S : Finset (Fin m)) (v : Fin n → Fin m → ℝ)
    (B : Fin n → Finset (Fin m)) : Prop :=
  Pack S B ∧ Covers S B ∧ Fair v B

lemma actual_score {v : Fin n → Fin m → ℝ} {b a : Fin n → ℝ}
    (ord : ∀ i, 0 ≤ b i ∧ b i ≤ a i)
    (vals : ∀ i, ∀ g ∈ S, v i g = b i ∨ a i ≤ v i g)
    (i : Fin n) (T : Finset (Fin m)) (hT : T ⊆ S) :
    (∑ x ∈ T, v i x) =
      T.card * b i + hits (fun j g => v j g ≠ b j) i T * (a i - b i) +
      ∑ x ∈ T, max (v i x - a i) 0 := by
  calc
    _ = ∑ x ∈ T, ((b i + if v i x ≠ b i then a i - b i else 0) +
        max (v i x - a i) 0) := by
      apply sum_congr rfl
      intro x hx
      by_cases h : v i x = b i
      · rw [h,if_neg (not_not.mpr rfl),max_eq_right (sub_nonpos.mpr (ord i).2)]
        simp
      · have high := (vals i x (hT hx)).resolve_left h
        rw [if_pos h,max_eq_left (sub_nonneg.mpr high)]
        ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_filter]
      simp [hits,mul_sub]

lemma rescale {a b r : ℝ} {x y p q : ℕ} (hb : 0 ≤ b) (ha : b ≤ a)
    (hr : r = if b = 0 then (m : ℝ) + 1 else (a-b)/b) (hy : y ≤ m)
    (h : (x : ℝ) + p * r ≤ y + q * r) :
    (x : ℝ) * b + p * (a-b) ≤ y * b + q * (a-b) := by
  by_cases z : b = 0
  · rw [if_pos z] at hr
    have le : p ≤ q := by
      by_contra! bad
      have a1 : (q : ℝ) + 1 ≤ p := by exact_mod_cast (show q+1 ≤ p from bad)
      have a2 : (y : ℝ) ≤ m := by exact_mod_cast hy
      have a3 : 0 ≤ r := by rw [hr]; positivity
      have u := mul_le_mul_of_nonneg_right a1 a3
      rw [add_mul,one_mul] at u
      linarith [show (0 : ℝ) ≤ x by positivity]
    rw [z,mul_zero,mul_zero,zero_add,zero_add]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (sub_nonneg.mpr (z ▸ ha))
  rw [if_neg z] at hr
  have e : r * b = a - b := by rw [hr,div_mul_cancel₀ _ z]
  have u := mul_le_mul_of_nonneg_right h hb
  rwa [add_mul,add_mul,mul_assoc,mul_assoc,e] at u

lemma core_solution (hn : 0 < n) (v : Fin n → Fin m → ℝ) (h : Core v S) :
    ∃ B, Solution S v B := by
  obtain ⟨b,a,ord,vals,uniq⟩ := h
  let E := fun i g => v i g ≠ b i
  let w := fun i g => max (v i g - a i) 0
  let r := fun i => if b i = 0 then (m : ℝ) + 1 else (a i - b i) / b i
  have hr (i) : 0 ≤ r i := by
    unfold r
    split
    · positivity
    · exact div_nonneg (sub_nonneg.mpr (ord i).2) (ord i).1
  have exc (i) (x) (hx : x ∈ S) (hw : 0 < w i x) : E i x ∧ ∀ j, E j x → j = i := by
    have lt : a i < v i x := by
      by_contra! bad
      exact hw.not_ge (max_le (sub_nonpos.mpr bad) le_rfl)
    refine ⟨((ord i).2.trans_lt lt).ne',?_⟩
    intro j hj
    by_contra ne
    exact hj (uniq i x hx lt j ne)
  obtain ⟨B,pk,cov,fair⟩ := normalized hn S E r hr w (fun _ _ => le_max_right _ _) exc
  refine ⟨B,pk,cov,?_⟩
  intro i j g hg
  rw [← sum_erase_add _ _ hg]
  apply add_le_add_left
  rw [actual_score ord vals i _ ((erase_subset _ _).trans (pk.1 j)),actual_score ord vals i _ (pk.1 i)]
  obtain ⟨base,extra⟩ := fair i j g hg
  refine add_le_add ?_ extra
  exact rescale (m := m) (r := r i) (ord i).1 (ord i).2 rfl
    (by simpa using card_le_univ (B i)) base

/-- If every bundle is envied, a permutation makes a strict Pareto improvement.
A minimal nonempty forward invariant set of the chosen enviers is a cycle. -/
private lemma rotate {n : ℕ} (hn : 0 < n) (u : Fin n → Fin n → ℝ)
    (h : ∀ j, ∃ i, u i i < u i j) :
    ∃ p : Equiv.Perm (Fin n), (∀ i, u i i ≤ u i (p i)) ∧ ∃ i, u i i < u i (p i) := by
  classical
  choose f hf using h
  let L := (univ : Finset (Finset (Fin n))).filter
    (fun S => S.Nonempty ∧ ∀ i ∈ S, f i ∈ S)
  have ne : L.Nonempty := ⟨univ, mem_filter.mpr
    ⟨mem_univ _, ⟨⟨0, hn⟩, mem_univ _⟩, fun _ _ => mem_univ _⟩⟩
  obtain ⟨S, hs, least⟩ := exists_min_image L Finset.card ne
  obtain ⟨_, ⟨x,hx⟩, closed⟩ := mem_filter.mp hs
  have sub : S.image f ⊆ S := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact closed z hz
  have eq : S.image f = S := eq_of_subset_of_card_le sub (least _ (mem_filter.mpr
    ⟨mem_univ _, ⟨f x, mem_image_of_mem _ hx⟩, fun y hy => mem_image_of_mem _ (sub hy)⟩))
  let q := fun j => if j ∈ S then f j else j
  have onto : Function.Surjective q := by
    intro y
    by_cases hy : y ∈ S
    · obtain ⟨z,hz,e⟩ := mem_image.mp (show y ∈ S.image f by rwa [eq])
      exact ⟨z, by simpa [q,hz] using e⟩
    · exact ⟨y, if_neg hy⟩
  let e := Equiv.ofBijective q ⟨Finite.injective_iff_surjective.mpr onto, onto⟩
  have better (j) (hj : j ∈ S) : u (e j) (e j) < u (e j) j := by
    have ee : e j = f j := if_pos hj
    rw [ee]
    exact hf j
  refine ⟨e.symm, ?_, e x, by simpa using better x hx⟩
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  by_cases hj : j ∈ S
  · exact (better j hj).le
  · rw [show e j = j from if_neg hj]

lemma source (hn : 0 < n) (v : Fin n → Fin m → ℝ) (ex : ∃ B, Solution S v B) :
    ∃ B, Solution S v B ∧ ∃ j, ∀ i, (∑ x ∈ B j, v i x) ≤ ∑ x ∈ B i, v i x := by
  obtain ⟨A,ha⟩ := ex
  let u := fun i (T : Finset (Fin m)) => ∑ x ∈ T, v i x
  obtain ⟨B,hb,best⟩ := exists_max_image (univ.filter (Solution S v))
    (fun B => ∑ i, u i (B i)) ⟨A,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have sol := (mem_filter.mp hb).2
  refine ⟨B,sol,?_⟩
  by_contra! bad
  obtain ⟨p,weak,k,strict⟩ := rotate hn (fun i j => u i (B j)) bad
  have perm : Solution S v (fun i => B (p i)) := by
    refine ⟨⟨fun i => sol.1.1 _,fun i j x hi hj => p.injective (sol.1.2 _ _ _ hi hj)⟩,?_,?_⟩
    · intro x hx
      obtain ⟨i,hi⟩ := sol.2.1 x hx
      exact ⟨p.symm i,by simpa using hi⟩
    · intro i j x hx
      exact (sol.2.2 i (p j) x hx).trans (add_le_add_left (weak i) _)
  exact (best _ (mem_filter.mpr ⟨mem_univ _,perm⟩)).not_gt
    (sum_lt_sum (fun i _ => weak i) ⟨k,mem_univ _,strict⟩)

lemma add_least (hn : 0 < n) (v : Fin n → Fin m → ℝ) (hv : ∀ i g, 0 ≤ v i g)
    (g : Fin m) (hg : g ∈ S) (least : ∀ i, ∀ x ∈ S, v i g ≤ v i x)
    (ex : ∃ B, Solution (S.erase g) v B) : ∃ C, Solution S v C := by
  obtain ⟨B,⟨pk,cov,fair⟩,r,low⟩ := source hn v ex
  let C := fun i => if i = r then insert g (B i) else B i
  have old (i x) (hx : x ∈ B i) : x ≠ g ∧ x ∈ S := mem_erase.mp (pk.1 _ hx)
  have mem (i x) : x ∈ C i ↔ (i = r ∧ x = g) ∨ x ∈ B i := by
    by_cases a : i = r <;> simp [C,a]
  have fresh (i) : g ∉ B i := fun h => (old i g h).1 rfl
  have grow (i) : (∑ x ∈ B i, v i x) ≤ ∑ x ∈ C i, v i x := by
    by_cases a : i = r
    · rw [show C i = insert g (B i) from if_pos a, sum_insert (fresh i)]
      exact le_add_of_nonneg_left (hv i g)
    · simp [C,a]
  refine ⟨C,⟨?_,?_⟩,?_,?_⟩
  · intro i x hx
    rcases (mem i x).mp hx with ⟨_,rfl⟩ | h
    · exact hg
    · exact (old i x h).2
  · intro i j x hi hj
    rcases (mem i x).mp hi with ⟨a,b⟩ | u <;> rcases (mem j x).mp hj with ⟨c,d⟩ | w
    · exact a.trans c.symm
    · exact ((old _ _ w).1 b).elim
    · exact ((old _ _ u).1 d).elim
    · exact pk.2 _ _ _ u w
  · intro x hx
    by_cases a : x = g
    · exact ⟨r,(mem r x).mpr (Or.inl ⟨rfl,a⟩)⟩
    obtain ⟨i,hi⟩ := cov x (mem_erase.mpr ⟨a,hx⟩)
    exact ⟨i,(mem i x).mpr (Or.inr hi)⟩
  · intro i j x hx
    by_cases hj : j = r
    · subst j
      have small : v i g ≤ v i x := by
        rcases (mem r x).mp hx with ⟨_,rfl⟩ | h
        · exact le_rfl
        · exact least i x (old _ _ h).2
      rw [show C r = insert g (B r) from if_pos rfl, sum_insert (fresh r),add_comm]
      exact add_le_add ((low i).trans (grow i)) small
    · rw [show C j = B j from if_neg hj] at hx ⊢
      exact (fair i j x hx).trans (add_le_add_left (grow i) _)

theorem strong (v : Fin n → Fin m → ℝ) (hn : 0 < n) (hv : ∀ i g, 0 ≤ v i g)
    (fam : Family v) :
    ∃ a : Fin m → Fin n, ∀ i j g, a g = j →
      bundleVal v a i j (some g) ≤ bundleVal v a i i none := by
  have solve (S : Finset (Fin m)) : ∃ B, Solution S v B := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases fam S with h | ⟨g,hg,hl⟩
      · exact core_solution hn v h
      · exact add_least hn v hv g hg hl (ih _ (erase_ssubset hg))
  obtain ⟨B,pk,cov,fair⟩ := solve univ
  choose a ha using fun x => cov x (mem_univ _)
  have own (x j) : a x = j ↔ x ∈ B j :=
    ⟨fun e => e ▸ ha x,fun h => pk.2 _ _ _ (ha x) h⟩
  refine ⟨a,?_⟩
  intro i j g h
  have hg := (own g j).mp h
  have left : univ.filter (fun x => a x = j ∧ some x ≠ some g) = (B j).erase g := by
    ext x
    simp [own,and_comm]
  have right : univ.filter (fun x => a x = i ∧ some x ≠ none) = B i := by
    ext x
    simp [own]
  unfold bundleVal
  rw [left,right]
  have bound := fair i j g hg
  rw [← sum_erase_add _ _ hg] at bound
  exact le_of_add_le_add_right bound

theorem proved : OMA.R_efx_existence_additive_R3.H1 := by
  intro n m v hn hv fam
  obtain ⟨a,ha⟩ := strong v hn hv fam
  exact ⟨a,fun i j _ g hg _ => ha i j g hg⟩

end PersonalizedEFX

theorem OMA.solution : OMA.R_efx_existence_additive_R3.H1 := PersonalizedEFX.proved

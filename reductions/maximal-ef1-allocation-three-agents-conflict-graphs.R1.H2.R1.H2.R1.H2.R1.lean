import OMAReductions.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1_H2_R1_H2_R1

/-!
# Five goods and necessary local obstructions in maximal EF1

Credit: @iKzN with OpenAI Codex
Source: https://arxiv.org/abs/2506.14149
Source: https://github.com/lefttosolve2/open-math-agents/pull/403484

Work with a set of active goods, so removal needs no relabelling.
We eliminate goods conflicting with all or none of the other active
goods. For the latter, optimize over EF1 packings and restore the
good to an unenvied bundle.

Maximize the total value of three distinct first picks. Each agent
prefers their pick to any unchosen good. Any maximal completion with
at most two goods per agent is EF1 by removing the first pick in the
compared bundle. Failure therefore forces a compatible triple based
at a first pick, with two spare goods. H1 handles the five-good case.
H2 concerns the remaining obstructions on six or more active goods.
-/

open Finset OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs
namespace OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1_H2_R1_H2_R1_H2_R1

/-- The five-item obstruction after choosing the first picks. -/
def H1 : Prop :=
  ∀ (m : ℕ) (s : Finset (Fin m)) (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℝ),
    (∀ i g, 0 < w i g) → s.card = 5 →
    (∀ x ∈ s, ∃ y ∈ s, G.Adj x y) →
    (∀ x ∈ s, ∃ y ∈ s, y ≠ x ∧ ¬ G.Adj x y) →
    ∀ f : Fin 3 → Fin m, Function.Injective f → (∀ i, f i ∈ s) →
    (∀ i x, x ∈ s → (∀ j, x ≠ f j) → w i x ≤ w i (f i)) →
    (∀ i j, w i (f j) ≤ w i (f i) ∨ w j (f i) ≤ w j (f j)) →
    ∀ (k : Fin 3) (x y : Fin m), x ∈ s → y ∈ s → (∀ j, x ≠ f j) →
    (∀ j, y ≠ f j) → x ≠ y → ¬ G.Adj x (f k) → ¬ G.Adj y (f k) → ¬ G.Adj x y →
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
      (∀ i, A i ⊆ s) ∧ (∀ i, (A i).Nonempty) ∧
      ∀ x ∈ s, (∀ j, x ∉ A j) → ∀ i, ∃ y ∈ A i, G.Adj x y

/-- Each choice of first picks must leave a jointly compatible pair. -/
def H2 : Prop :=
  ∀ (m : ℕ) (s : Finset (Fin m)) (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℝ),
    (∀ i g, 0 < w i g) → 6 ≤ s.card →
    (∀ x ∈ s, ∃ y ∈ s, G.Adj x y) →
    (∀ x ∈ s, ∃ y ∈ s, y ≠ x ∧ ¬ G.Adj x y) →
    (∀ f : Fin 3 → Fin m, Function.Injective f → (∀ i, f i ∈ s) →
      (∀ i x, x ∈ s → (∀ j, x ≠ f j) → w i x ≤ w i (f i)) →
      (∀ i j, w i (f j) ≤ w i (f i) ∨ w j (f i) ≤ w j (f j)) →
      ∃ (k : Fin 3) (x y : Fin m), x ∈ s ∧ y ∈ s ∧ (∀ j, x ≠ f j) ∧
        (∀ j, y ≠ f j) ∧ x ≠ y ∧ ¬ G.Adj x (f k) ∧ ¬ G.Adj y (f k) ∧ ¬ G.Adj x y) →
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
      (∀ i, A i ⊆ s) ∧ (∀ i, (A i).Nonempty) ∧
      ∀ x ∈ s, (∀ j, x ∉ A j) → ∀ i, ∃ y ∈ A i, G.Adj x y


variable {m : ℕ} {G : SimpleGraph (Fin m)} {s : Finset (Fin m)}
  {w : Fin 3 → Fin m → ℝ} {A : Fin 3 → Finset (Fin m)}

-- Maximize the sum of the three agents' first picks.
theorem anchors (s : Finset (Fin m)) (w : Fin 3 → Fin m → ℝ) (hs : 3 ≤ s.card) :
    ∃ f : Fin 3 → Fin m, Function.Injective f ∧ (∀ i, f i ∈ s) ∧
      (∀ i x, x ∈ s → (∀ j, x ≠ f j) → w i x ≤ w i (f i)) ∧
      (∀ i j, w i (f j) ≤ w i (f i) ∨ w j (f i) ≤ w j (f j)) := by
  classical
  let T := univ.filter (fun f : Fin 3 → Fin m => Function.Injective f ∧ ∀ i, f i ∈ s)
  have ne : T.Nonempty := by
    obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin 3) ≤ Fintype.card ↥s by simpa using hs)
    exact ⟨fun i => (p i).val, mem_filter.mpr ⟨mem_univ _,
      fun _ _ he => p.injective (Subtype.ext he), fun i => (p i).property⟩⟩
  obtain ⟨f,hf,hmax⟩ := exists_max_image T (fun f => ∑ i, w i (f i)) ne
  obtain ⟨inj, sub⟩ := (mem_filter.mp hf).2
  refine ⟨f,inj,sub,?_,?_⟩
  · intro i x hx new
    by_contra! h
    let g (j : Fin 3) := if j = i then x else f j
    have hg : g ∈ T := by
      refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
      · intro a b eq
        unfold g at eq
        split at eq <;> split at eq
        · exact ‹a = i›.trans ‹b = i›.symm
        · exact (new b eq).elim
        · exact (new a eq.symm).elim
        · exact inj eq
      · intro j
        unfold g
        split
        · exact hx
        · exact sub j
    apply (hmax g hg).not_gt
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,by simpa [g] using h⟩
    by_cases hj : j = i
    · subst j; simpa [g] using h.le
    · simp [g,hj]
  · intro i j
    by_contra! h
    let e := Equiv.swap i j
    have he : f ∘ e ∈ T :=
      mem_filter.mpr ⟨mem_univ _,inj.comp e.injective, fun k => sub _⟩
    apply (hmax _ he).not_gt
    refine sum_lt_sum (fun k _ => ?_) ⟨i,mem_univ _,by simpa [e] using h.1⟩
    by_cases a : k = i
    · subst k; simpa [e] using h.1.le
    by_cases b : k = j
    · subst k; simpa [e] using h.2.le
    simp [e, Equiv.swap_apply_of_ne_of_ne a b]

theorem grow (ha : IsFeasible G A) {x : Fin m}
    (fresh : ∀ i, x ∉ A i) (j : Fin 3) (free : ∀ g ∈ A j, ¬ G.Adj x g) :
    let B := fun i => if i = j then insert x (A i) else A i
    IsFeasible G B ∧ (∀ i, A i ⊆ B i) ∧ x ∈ B j ∧
      (∀ i y, y ∈ B i → y = x ∨ y ∈ A i) := by
  intro B
  have old (i y) (hy : y ∈ B i) : y = x ∧ i = j ∨ y ∈ A i := by
    by_cases hi : i = j
    · simpa [B, hi] using hy
    · simp [B, hi] at hy ⊢
      exact hy
  refine ⟨⟨?_,?_⟩,?_,by simp [B],fun i y hy => (old i y hy).imp_left And.left⟩
  · intro i k ne
    apply disjoint_left.mpr
    intro y hi hk
    rcases old i y hi with ⟨rfl,rfl⟩ | h
    · exact (old k y hk).elim (fun p => ne p.2.symm) (fresh k)
    rcases old k y hk with ⟨rfl,_⟩ | h'
    · exact fresh _ h
    · exact disjoint_left.mp (ha.1 i k ne) h h'
  · intro i u hu v hv
    rcases old i u hu with ⟨rfl,rfl⟩ | h
    · rcases old i v hv with ⟨rfl,_⟩ | h'
      · exact G.irrefl
      · exact free _ h'
    rcases old i v hv with ⟨rfl,rfl⟩ | h'
    · exact fun he => free _ h he.symm
    · exact ha.2 i u h v h'
  · intro i
    unfold B
    split
    · exact subset_insert _ _
    · exact Subset.rfl

-- Complete the anchors arbitrarily. Without a compatible triple based
-- at an anchor, removing that anchor leaves at most one spare item.
theorem force_pair (hw : ∀ i g, 0 < w i g)
    (bad : ¬ (∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
      (∀ i, A i ⊆ s) ∧ (∀ i, (A i).Nonempty) ∧
      ∀ x ∈ s, (∀ j, x ∉ A j) → ∀ i, ∃ y ∈ A i, G.Adj x y))
    (f : Fin 3 → Fin m) (inj : Function.Injective f) (sub : ∀ i, f i ∈ s)
    (dom : ∀ i x, x ∈ s → (∀ j, x ≠ f j) → w i x ≤ w i (f i)) :
      ∃ (k : Fin 3) (x y : Fin m), x ∈ s ∧ y ∈ s ∧ (∀ j, x ≠ f j) ∧
        (∀ j, y ≠ f j) ∧ x ≠ y ∧ ¬ G.Adj x (f k) ∧ ¬ G.Adj y (f k) ∧ ¬ G.Adj x y := by
  classical
  let T := univ.filter (fun A : Fin 3 → Finset (Fin m) =>
    IsFeasible G A ∧ (∀ i, A i ⊆ s) ∧ ∀ i, f i ∈ A i)
  have ne : T.Nonempty := by
    refine ⟨fun i => {f i},mem_filter.mpr ⟨mem_univ _,⟨?_,?_⟩,?_,?_⟩⟩
    · intro i j h
      simpa using inj.ne h
    · intro i u hu v hv
      simp only [mem_singleton] at hu hv
      rw [hu,hv]; exact G.irrefl
    · simpa using sub
    · simp
  obtain ⟨A,ha,opt⟩ := exists_max_image T (fun A => ∑ i, (A i).card) ne
  obtain ⟨feas,inc,first⟩ := (mem_filter.mp ha).2
  have maximal (x) (hx : x ∈ s) (fresh : ∀ j, x ∉ A j) (i) :
      ∃ y ∈ A i, G.Adj x y := by
    by_contra! h
    let B (j) := if j = i then insert x (A j) else A j
    obtain ⟨good,extn,_,new⟩ := grow feas fresh i h
    have hb : B ∈ T := by
      refine mem_filter.mpr ⟨mem_univ _,good,?_,fun j => extn _ (first j)⟩
      intro j y hy
      rcases new j y hy with rfl | ho
      · exact hx
      · exact inc _ ho
    apply (opt B hb).not_gt
    refine sum_lt_sum (fun j _ => card_le_card (extn j)) ⟨i,mem_univ _,?_⟩
    simp [B,fresh i]
  have spare (i x) (hx : x ∈ (A i).erase (f i)) : ∀ j, x ≠ f j := by
    intro j he
    by_cases h : i = j
    · exact (mem_erase.mp hx).1 (h.symm ▸ he)
    · exact disjoint_left.mp (feas.1 _ _ h) (mem_erase.mp hx).2 (he.symm ▸ first j)
  by_contra! deny
  apply bad
  refine ⟨A,feas,?_,inc,fun i => ⟨_,first i⟩,maximal⟩
  intro i j
  right
  refine ⟨f j,first j,?_⟩
  have le : ((A j).erase (f j)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have a := (mem_erase.mp hx).2
    have b := (mem_erase.mp hy).2
    by_contra ne'
    exact feas.2 j _ a _ b (deny j x y (inc j a) (inc j b) (spare j x hx) (spare j y hy) ne'
      (feas.2 j _ a _ (first j)) (feas.2 j _ b _ (first j)))
  have own : w i (f i) ≤ ∑ t ∈ A i, w i t := by
    rw [← sum_erase_add _ _ (first i)]
    exact le_add_of_nonneg_left (sum_nonneg fun g _ => (hw i g).le)
  refine le_trans ?_ own
  by_cases hn : ((A j).erase (f j)).Nonempty
  · obtain ⟨x,hx⟩ := hn
    rw [sum_eq_single_of_mem x hx (fun y hy ne => (ne (card_le_one.mp le y hy x hx)).elim)]
    exact dom i x (inc j (mem_erase.mp hx).2) (spare j x hx)
  · rw [not_nonempty_iff_eq_empty.mp hn, sum_empty]
    exact (hw i _).le

-- If every bundle is envied, a swap or a three-cycle strictly improves
-- some agent and makes no agent worse off.
private lemma cycle_three (v : Fin 3 → Fin 3 → ℝ)
    (envy : ∀ j, ∃ i, v i i < v i j) :
    ∃ π : Equiv.Perm (Fin 3), (∀ i, v i i ≤ v i (π i)) ∧ ∃ i, v i i < v i (π i) := by
  choose f hf using envy
  have move (i) : f i ≠ i := fun h => by have := hf i; rw [h] at this; exact lt_irrefl _ this
  by_cases pair : ∃ i, f (f i) = i
  · obtain ⟨i,hi⟩ := pair
    refine ⟨Equiv.swap i (f i),?_,f i, by simpa using hf i⟩
    intro j
    by_cases h : j = i
    · subst j
      have hh := hf (f i)
      rw [hi] at hh
      simpa using hh.le
    by_cases b : j = f i
    · subst j; simpa using (hf i).le
    rw [Equiv.swap_apply_of_ne_of_ne h b]
  push Not at pair
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have split : ∀ a b c x : Fin 3, a ≠ b → c ≠ a → c ≠ b → x = a ∨ x = b ∨ x = c :=
      by decide
    rcases split i j (f i) (f (f i)) ne (move i) (by rw [e]; exact move _) with h | h | h
    · exact pair i h
    · rw [e] at h; exact pair j h
    · exact move _ h
  let π := (Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩).symm
  have better (i : Fin 3) : v i i < v i (π i) := by
    have he : f (π i) = i := π.symm_apply_apply _
    have hi := hf (π i)
    rwa [he] at hi
  exact ⟨π, fun i => (better i).le, 0, better 0⟩

private lemma peaceful (ok : ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
      (∀ i, A i ⊆ s) ∧ (∀ i, (A i).Nonempty) ∧
      ∀ x ∈ s, (∀ j, x ∉ A j) → ∀ i, ∃ y ∈ A i, G.Adj x y) :
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
      (∀ i, A i ⊆ s) ∧ (∀ i, (A i).Nonempty) ∧
      (∀ x ∈ s, (∀ j, x ∉ A j) → ∀ i, ∃ y ∈ A i, G.Adj x y) ∧
      ∃ j, ∀ i, (∑ g ∈ A j, w i g) ≤ ∑ g ∈ A i, w i g := by
  classical
  let T := univ.filter (fun A : Fin 3 → Finset (Fin m) =>
    IsFeasible G A ∧ IsEF1 w A ∧ (∀ i, A i ⊆ s) ∧ (∀ i, (A i).Nonempty) ∧
      ∀ x ∈ s, (∀ j, x ∉ A j) → ∀ i, ∃ y ∈ A i, G.Adj x y)
  have nn : T.Nonempty := by
    obtain ⟨B,hB⟩ := ok
    exact ⟨B,mem_filter.mpr ⟨mem_univ _,hB⟩⟩
  obtain ⟨B,hb,opt⟩ := exists_max_image T (fun B => ∑ i, ∑ g ∈ B i, w i g) nn
  obtain ⟨feas,fair,inc,ne,done⟩ := (mem_filter.mp hb).2
  refine ⟨B,feas,fair,inc,ne,done,?_⟩
  by_contra! h
  obtain ⟨π,weak,j,hj⟩ := cycle_three (fun i k => ∑ g ∈ B k, w i g) h
  have he : B ∘ π ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _,⟨fun i k ni => feas.1 _ _ (π.injective.ne ni),
      fun i => feas.2 _⟩,?_,fun i => inc _,fun i => ne _,?_⟩
    · intro i k
      rcases fair i (π k) with hh | ⟨g,hg,val⟩
      · exact Or.inl hh
      · exact Or.inr ⟨g,hg,val.trans (weak i)⟩
    · intro x hx new i
      exact done x hx (fun k => by simpa using new (π.symm k)) (π i)
  exact (opt _ he).not_gt (sum_lt_sum (fun i _ => weak i) ⟨j,mem_univ _,hj⟩)

private theorem restore (hw : ∀ i g, 0 < w i g) (x : Fin m) (hx : x ∈ s)
    (easy : (∀ y ∈ s, ¬ G.Adj x y) ∨ (∀ y ∈ s, y ≠ x → G.Adj x y))
    (ok : ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
      (∀ i, A i ⊆ s.erase x) ∧ (∀ i, (A i).Nonempty) ∧
      ∀ z ∈ s.erase x, (∀ j, z ∉ A j) → ∀ i, ∃ y ∈ A i, G.Adj z y) :
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
      (∀ i, A i ⊆ s) ∧ (∀ i, (A i).Nonempty) ∧
      ∀ x ∈ s, (∀ j, x ∉ A j) → ∀ i, ∃ y ∈ A i, G.Adj x y := by
  obtain ⟨B,hb,fair,inc,ne,done,j,best⟩ := peaceful ok
  have fresh (i) : x ∉ B i := fun hi => notMem_erase x s (inc i hi)
  have old (i) : B i ⊆ s := (inc i).trans (erase_subset _ _)
  rcases easy with free | all
  · let C (i) := if i = j then insert x (B i) else B i
    obtain ⟨good,extn,new,part⟩ := grow hb fresh j (fun y hy => free _ (old j hy))
    refine ⟨C,good,?_,?_,fun i => (ne i).mono (extn _),?_⟩
    · intro i k
      have le : (∑ g ∈ B i, w i g) ≤ ∑ g ∈ C i, w i g :=
        sum_le_sum_of_subset_of_nonneg (extn i) (fun g _ _ => (hw i g).le)
      by_cases hk : k = j
      · subst k
        right
        refine ⟨x,new,?_⟩
        simpa [C,fresh j] using (best i).trans le
      · have eq : C k = B k := by simp [C,hk]
        rw [eq]
        rcases fair i k with h | ⟨g,hg,val⟩
        · exact Or.inl h
        · exact Or.inr ⟨g,hg,val.trans le⟩
    · intro i y hy
      rcases part i y hy with rfl | ho
      · exact hx
      · exact old _ ho
    · intro z hz h i
      have hn : z ≠ x := fun e => h j (e.symm ▸ new)
      obtain ⟨y,hy,adj⟩ := done z (mem_erase.mpr ⟨hn,hz⟩) (fun k he => h k (extn _ he)) i
      exact ⟨y,extn _ hy,adj⟩
  · refine ⟨B,hb,fair,old,ne,?_⟩
    intro z hz h i
    by_cases hz' : z = x
    · subst z
      obtain ⟨y,hy⟩ := ne i
      exact ⟨y,hy,all y (old i hy) (mem_erase.mp (inc i hy)).1⟩
    · exact done z (mem_erase.mpr ⟨hz',hz⟩) h i

theorem five_cover (f : Fin 3 → Fin m) (inj : Function.Injective f) (sub : ∀ i, f i ∈ s)
    (x y : Fin m) (xs : x ∈ s) (ys : y ∈ s) (xf : ∀ i, x ≠ f i)
    (yf : ∀ i, y ≠ f i) (ne : x ≠ y) :
    5 ≤ s.card ∧ (s.card = 5 → ∀ g ∈ s, g = x ∨ g = y ∨ ∃ i, f i = g) := by
  let T := univ.image f
  have xT : x ∉ T := by simpa [T,eq_comm] using xf
  have yT : y ∉ T := by simpa [T,eq_comm] using yf
  have sz : T.card = 3 := by simp [T,card_image_of_injective _ inj]
  have sub' : insert x (insert y T) ⊆ s := by
    refine insert_subset xs (insert_subset ys ?_)
    exact image_subset_iff.mpr (fun k _ => sub k)
  have size : (insert x (insert y T)).card = 5 := by
    rw [card_insert_of_notMem (by simp [ne,xT]),card_insert_of_notMem yT,sz]
  refine ⟨by rw [← size]; exact card_le_card sub',?_⟩
  intro five g hg
  have eq := eq_of_subset_of_card_le sub' (by omega)
  rw [← eq] at hg
  simpa [T] using hg

theorem solve (h1 : H1) (h2 : H2) (G : SimpleGraph (Fin m))
    (hw : ∀ i g, 0 < w i g) (s : Finset (Fin m)) (hs : 3 ≤ s.card) :
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
      (∀ i, A i ⊆ s) ∧ (∀ i, (A i).Nonempty) ∧
      ∀ x ∈ s, (∀ j, x ∉ A j) → ∀ i, ∃ y ∈ A i, G.Adj x y := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_contra bad
    have forced (f : Fin 3 → Fin m) (inj : Function.Injective f) (sub : ∀ i, f i ∈ s)
        (dom : ∀ i x, x ∈ s → (∀ j, x ≠ f j) → w i x ≤ w i (f i)) :=
      force_pair hw bad f inj sub dom
    obtain ⟨f,inj,sub,dom,swap⟩ := anchors s w hs
    obtain ⟨k,x,y,hx,hy,xf,yf,ne,ex,ey,xy⟩ := forced f inj sub dom
    have five := (five_cover f inj sub x y hx hy xf yf ne).1
    have neither (z) (hz : z ∈ s) :
        (∃ g ∈ s, G.Adj z g) ∧ ∃ g ∈ s, g ≠ z ∧ ¬ G.Adj z g := by
      have prev := ih _ (erase_ssubset hz)
        (show 3 ≤ (s.erase z).card by rw [card_erase_of_mem hz]; omega)
      constructor
      · by_contra! h
        exact bad (restore hw z hz (Or.inl h) prev)
      · by_contra! h
        exact bad (restore hw z hz (Or.inr h) prev)
    have left := fun z hz => (neither z hz).1
    have right := fun z hz => (neither z hz).2
    apply bad
    by_cases sm : s.card = 5
    · exact h1 _ s G w hw sm left right f inj sub dom swap k x y hx hy xf yf ne ex ey xy
    · exact h2 _ s G w hw (by omega) left right (fun p pi ps pd _ => forced p pi ps pd)

theorem main : H1 → H2 → OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  apply OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1_H2_R1_H2_R1.converse
  intro n hn G w hw
  obtain ⟨A,ha,hf,_,_,ok⟩ := solve h1 h2 G hw univ (by simp; omega)
  exact ⟨A,ha,fun x => ok x (mem_univ _),hf⟩

end OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1_H2_R1_H2_R1_H2_R1

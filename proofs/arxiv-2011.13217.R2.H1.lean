import OMAReductions.R_arxiv_2011_13217_R2

open Filter Topology Finset OMA.S_arxiv_2011_13217
open scoped Classical
namespace IncidenceGame
variable {n m b : ℕ}
abbrev V (n : ℕ) := Finset (Fin n)
abbrev H (n : ℕ) := Finset (V n)

-- Breaker protects disjoint sets of m+1 vertices. Every set still available at the start
-- of a round is completely untouched. Hall supplies the sets by cloning each edge.
private lemma block {E : H n} (hm : m ≤ b) (A : E → V n)
    (hs : ∀ i, A i ⊆ i.val) (hc : ∀ i, m < (A i).card)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (t : ℕ) (U C : V n) (h : ∀ i, A i ⊆ U ∨ ¬ A i ⊆ U ∪ C)
    (hu : Disjoint U C) : ¬makerWins E m b t U C := by
  induction t generalizing U C with
  | zero =>
    rw [makerWins]
    rintro ⟨e, he, hec⟩
    let i : E := ⟨e,he⟩
    have hi := (hs i).trans hec
    rcases h i with h'|h'
    · obtain ⟨a,ha⟩ := card_pos.mp (Nat.zero_lt_of_lt (hc i))
      exact disjoint_left.mp hu (h' ha) (hi ha)
    · exact h' (hi.trans (subset_union_right))
  | succ t ih =>
    rw [makerWins]
    rintro ⟨M,hM,hm',hw⟩
    let I := univ.filter fun i : E => A i ⊆ U ∧ (A i ∩ M).Nonempty
    have hit (i) (hi : i ∈ I) := (mem_filter.mp hi).2
    choose f hf using fun i hi => (hit i hi).2
    have hI : I.card ≤ M.card := by
      rw [← card_attach (s := I)]
      apply card_le_card_of_injOn (fun i : I => f i i.property)
      · intro i _
        exact (mem_inter.mp (hf i i.property)).2
      · intro i _ j _ hij
        change f i i.property = f j j.property at hij
        apply Subtype.ext
        by_contra hn
        exact disjoint_left.mp (hd i j hn) (mem_inter.mp (hf i i.property)).1
          (hij.symm ▸ (mem_inter.mp (hf j j.property)).1)
    have hrem (i) (hi : i ∈ I) : (A i \ M).Nonempty := by
      apply sdiff_nonempty.mpr
      exact fun ha => (hc i).not_ge ((card_le_card ha).trans (hm'.le.trans (min_le_left _ _)))
    choose g hg using hrem
    let D := I.attach.image fun i => g i.val i.property
    have hD : D ⊆ U \ M := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨hl,hr⟩ := mem_sdiff.mp (hg i i.property)
      exact mem_sdiff.mpr ⟨(hit i i.property).1 hl, hr⟩
    have hDc : D.card ≤ b := card_image_le.trans (by rw [card_attach]; omega)
    obtain ⟨B,hDB,hB,hBc⟩ := exists_subsuperset_card_eq hD
      (le_min hDc (card_le_card hD)) (min_le_right b _)
    refine ih _ _ ?_ ?_ (hw B hB hBc)
    · intro i
      by_cases hi : i ∈ I
      · right
        intro hh
        have hgB : g i hi ∈ B := hDB (mem_image.mpr ⟨⟨i,hi⟩,mem_attach _ _,rfl⟩)
        have hg' := mem_sdiff.mp (hg i hi)
        rcases mem_union.mp (hh hg'.1) with hb|hc'
        · exact (mem_sdiff.mp hb).2 hgB
        rcases mem_union.mp hc' with hc'|hc'
        · exact disjoint_left.mp hu ((hit i hi).1 hg'.1) hc'
        · exact hg'.2 hc'
      · by_cases hk : A i ⊆ (U \ M) \ B ∪ (C ∪ M)
        · left
          have ha := (h i).resolve_right (fun hn => hn (hk.trans (by grind)))
          intro a ha'
          rcases mem_union.mp (hk ha') with hb|hb
          · exact hb
          rcases mem_union.mp hb with hh|hh
          · exact (disjoint_left.mp hu (ha ha') hh).elim
          · exact (hi (mem_filter.mpr ⟨mem_univ _,ha,a,mem_inter.mpr ⟨ha',hh⟩⟩)).elim
        · exact Or.inr hk
    · simp only [disjoint_left] at hu ⊢
      grind

private def supp (E : H n) : V n := E.biUnion id

private lemma obstruction {E : H n} (hm : m ≤ b) (hw : makerWins E m b n univ ∅) :
    ∃ D ⊆ E, (supp D).card < (m+1)*D.card := by
  by_contra! h
  let T := fun i : E × Fin (m+1) => i.1.val
  have ht (s : Finset (E × Fin (m+1))) : s.card ≤ (s.biUnion T).card := by
    let J := s.image Prod.fst
    have hj : J.image Subtype.val ⊆ E := by
      intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact i.property
    have he : supp (J.image Subtype.val) = s.biUnion T := by
      ext v
      simp [supp, J, T]
    have hi := h _ hj
    rw [he,card_image_of_injective _ Subtype.val_injective, mul_comm] at hi
    apply le_trans _ hi
    have hsub : s ⊆ J ×ˢ (univ : Finset (Fin (m+1))) :=
      fun i hi => mem_product.mpr ⟨mem_image_of_mem _ hi, mem_univ _⟩
    simpa using card_le_card hsub
  obtain ⟨f,hf,hT⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp ht
  let A := fun i : E => univ.image fun j : Fin (m+1) => f (i,j)
  refine block hm A ?_ ?_ ?_ n univ ∅ (fun _ => Or.inl (subset_univ _)) (by simp) hw
  · intro i v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact hT (i,j)
  · intro i
    have hi : Function.Injective (fun j : Fin (m+1) => f (i,j)) :=
      fun _ _ he => (Prod.mk.inj (hf he)).2
    simp [A,card_image_of_injective _ hi]
  · intro i j hij
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    obtain ⟨d,_,he⟩ := mem_image.mp hv'
    exact hij (Prod.mk.inj (hf he.symm)).1


private structure Critical (m : ℕ) (D : H n) : Prop where
  size : ∀ e ∈ D, e.card = m+2
  small : (supp D).card < (m+1)*D.card
  minimal : ∀ A ⊂ D, (m+1)*A.card ≤ (supp A).card

private lemma supp_mono {A D : H n} (h : A ⊆ D) : supp A ⊆ supp D :=
  biUnion_subset_biUnion_of_subset_left _ h

private lemma supp_mem {A : H n} {v : Fin n} :
    v ∈ supp A ↔ ∃ e ∈ A, v ∈ e := mem_biUnion

private lemma supp_union (A D : H n) : supp (A ∪ D) = supp A ∪ supp D :=
  union_biUnion

private lemma Critical.shared {D : H n} (h : Critical m D) {e : V n} (he : e ∈ D)
    {v : Fin n} (hv : v ∈ e) : ∃ w ∈ e.erase v, w ∈ supp (D.erase e) := by
  by_contra! hh
  have hd : Disjoint (e.erase v) (supp (D.erase e)) := disjoint_left.mpr hh
  have hs : e.erase v ∪ supp (D.erase e) ⊆ supp D :=
    union_subset ((erase_subset _ _).trans (fun _ hw => supp_mem.mpr ⟨e,he,hw⟩))
      (supp_mono (erase_subset _ _))
  have hi := card_le_card hs
  rw [card_union_of_disjoint hd,card_erase_of_mem hv,h.size e he] at hi
  have hj := h.minimal _ (erase_ssubset he)
  have heq : D.card = (D.erase e).card + 1 := (card_erase_add_one he).symm
  have hk := h.small
  rw [heq,mul_add,mul_one] at hk
  omega

private lemma Critical.contact {D A : H n} (h : Critical m D) (ha : A ⊆ D)
    (hne : A.Nonempty) (hst : (supp A).card = (m+1)*A.card) :
    ∃ w ∈ supp A, w ∈ supp (D \ A) := by
  by_contra! hh
  have hd : Disjoint (supp A) (supp (D \ A)) := disjoint_left.mpr hh
  have hu : A ∪ (D \ A) = D := union_sdiff_of_subset ha
  have hi := h.small
  have eq : supp D = supp A ∪ supp (D \ A) := by rw [← supp_union,hu]
  rw [eq,card_union_of_disjoint hd,hst] at hi
  have hs : D \ A ⊂ D := by
    obtain ⟨e,he⟩ := hne
    exact ⟨sdiff_subset,fun h' => (mem_sdiff.mp (h' (ha he))).2 he⟩
  have hj := h.minimal _ hs
  have hk := card_sdiff_add_card_eq_card ha
  have hl := congrArg (fun k => (m+1)*k) hk
  simp only [mul_add] at hl
  omega

-- A is the exposed part of a minimal obstruction D. Before the first collision
-- the explored set T has one surplus vertex. After it, we may restart anywhere
-- in T, and the next collision certifies positive excess.
private def Trail (m i : ℕ) (E : H n) (T : V n) (v : Fin n) : Prop :=
  ∃ D A : H n, Critical m D ∧ A ⊆ D ∧ D \ A ⊆ E ∧ supp A ⊆ T ∧ T ⊆ supp D ∧
    T.card = (m+1)*A.card + i ∧ v ∈ T ∧ v ∈ supp (D \ A)

private lemma start_trail {E : H n} (hs : ∀ e ∈ E, e.card = m+2)
    (hm : m ≤ b) (hw : makerWins E m b n univ ∅) :
    ∃ v, Trail m 1 E {v} v := by
  obtain ⟨D,hD,hd⟩ := obstruction hm hw
  let L := E.powerset.filter fun A => (supp A).card < (m+1)*A.card
  obtain ⟨F,hF,hmin⟩ := exists_min_image L Finset.card
    ⟨D,mem_filter.mpr ⟨mem_powerset.mpr hD,hd⟩⟩
  obtain ⟨hf,hc⟩ := mem_filter.mp hF
  have hfe := mem_powerset.mp hf
  have hcrit : Critical m F := by
    refine ⟨fun e he => hs e (hfe he),hc,?_⟩
    intro A ha
    by_contra! hn
    exact (card_lt_card ha).not_ge (hmin A
      (mem_filter.mpr ⟨mem_powerset.mpr (ha.1.trans hfe),hn⟩))
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < F.card by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,mul_zero] at hc
    omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < e.card by rw [hs e (hfe he)]; omega)
  refine ⟨v,F,∅,hcrit,empty_subset _,by simpa using hfe,by simp [supp],singleton_subset_iff.mpr (supp_mem.mpr ⟨e,he,hv⟩),by simp,by simp,?_⟩
  rw [sdiff_empty]
  exact supp_mem.mpr ⟨e,he,hv⟩

private lemma advance {E : H n} {T : V n} {v : Fin n} {i : ℕ}
    (hi : i ≤ 1) (h : Trail m i E T v) :
    ∃ e ∈ E, v ∈ e ∧
      ((∃ w ∈ e.erase v, Trail m i (E.erase e) (T ∪ e) w) ∨
       (∃ w ∈ T.erase v, w ∈ e ∧
         (i = 0 ∨ (∃ z ∈ (T.erase v).erase w, z ∈ e) ∨
          ∃ u ∈ T ∪ e, Trail m 0 (E.erase e) (T ∪ e) u))) := by
  obtain ⟨D,A,hD,ha,hr,ht,hTD,hc,hv,hv'⟩ := h
  obtain ⟨e,he,hve⟩ := supp_mem.mp hv'
  refine ⟨e,hr he,hve,?_⟩
  obtain ⟨hed,hea⟩ := mem_sdiff.mp he
  have ha' := insert_subset hed ha
  have hr' : D \ insert e A ⊆ E.erase e := by
    intro f hf
    obtain ⟨hf,hn⟩ := mem_sdiff.mp hf
    simp only [mem_insert,not_or] at hn
    exact mem_erase.mpr ⟨hn.1,hr (mem_sdiff.mpr ⟨hf,hn.2⟩)⟩
  have ht' : supp (insert e A) ⊆ T ∪ e := by
    intro w hw
    obtain ⟨f,hf,hfw⟩ := supp_mem.mp hw
    rcases mem_insert.mp hf with rfl|hf
    · exact mem_union_right _ hfw
    · exact mem_union_left _ (ht (supp_mem.mpr ⟨f,hf,hfw⟩))
  have hall : T ∪ e ⊆ supp D :=
    union_subset hTD (fun _ hz => supp_mem.mpr ⟨e,hed,hz⟩)
  have heq := card_union_add_card_inter T e
  rw [hc,hD.size e hed] at heq
  have hk : (m+1)*(insert e A).card = (m+1)*A.card + (m+1) := by
    rw [card_insert_of_notMem hea,mul_add,mul_one]
  by_cases hw : ∃ w ∈ T.erase v, w ∈ e
  · obtain ⟨w,hw,hwe⟩ := hw
    refine Or.inr ⟨w,hw,hwe,?_⟩
    by_cases hz : ∃ z ∈ (T.erase v).erase w, z ∈ e
    · exact Or.inr (Or.inl hz)
    by_cases hi' : i = 0
    · exact Or.inl hi'
    have htwo : T ∩ e = {w,v} := by
      ext z
      simp only [mem_inter,mem_insert,mem_singleton]
      simp only [mem_erase] at hw hz
      grind
    rw [htwo,card_insert_of_notMem (by simpa using (mem_erase.mp hw).1),card_singleton] at heq
    have hsize : (T ∪ e).card = (m+1)*(insert e A).card := by omega
    have hlo : (m+1)*(insert e A).card ≤ (supp (insert e A)).card := by
      by_cases hfull : insert e A = D
      · rw [hfull] at hsize ⊢
        exact hsize.ge.trans (card_le_card hall)
      exact hD.minimal _ (Finset.ssubset_iff_subset_ne.mpr ⟨ha',hfull⟩)
    have hst := le_antisymm ((card_le_card ht').trans hsize.le) hlo
    obtain ⟨u,hu,hu'⟩ := hD.contact ha' (insert_nonempty _ _) hst
    exact Or.inr (Or.inr ⟨u,ht' hu,D,insert e A,hD,ha',hr',ht',hall,by omega,ht' hu,hu'⟩)
  · have hone : T ∩ e = {v} := by
      ext z
      simp only [mem_inter,mem_singleton]
      simp only [mem_erase] at hw
      grind
    rw [hone,card_singleton] at heq
    obtain ⟨w,hw',hwD⟩ := hD.shared hed hve
    obtain ⟨f,hf,hwf⟩ := supp_mem.mp hwD
    have hfa : f ∉ A := fun ha => hw ⟨w,mem_erase.mpr
      ⟨(mem_erase.mp hw').1,ht (supp_mem.mpr ⟨f,ha,hwf⟩)⟩,(mem_erase.mp hw').2⟩
    refine Or.inl ⟨w,hw',D,insert e A,hD,ha',hr',ht',hall,by omega,
      mem_union_right _ (mem_erase.mp hw').2,supp_mem.mpr ⟨f,?_,hwf⟩⟩
    simp only [mem_erase] at hf
    simp [hf,hfa]


noncomputable section
private def prob (p : ℝ) (S : H n) (P : H n → Prop) : ℝ :=
  ∑ E ∈ S.powerset, p^E.card * (1-p)^(S.card-E.card) * (if P E then 1 else 0)

variable {p : ℝ} {S : H n} {P Q : H n → Prop}

private lemma expose (e : V n) (he : e ∉ S) (p : ℝ) (P : H n → Prop) :
    prob p (insert e S) P = (1-p)*prob p S P + p*prob p S (fun E => P (insert e E)) := by
  unfold prob
  rw [sum_powerset_insert he, mul_sum, mul_sum, card_insert_of_notMem he]
  congr 1
  · apply sum_congr rfl
    intro E hE
    have := card_le_card (mem_powerset.mp hE)
    rw [show S.card+1-E.card=S.card-E.card+1 by omega, pow_succ]
    ring
  · apply sum_congr rfl
    intro E hE
    have h : e ∉ E := fun h => he (mem_powerset.mp hE h)
    rw [card_insert_of_notMem h, Nat.add_sub_add_right, pow_succ]
    ring

private lemma prob_all (p : ℝ) (S : H n) : prob p S (fun _ => True) = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [prob]
  | @insert e S he ih => rw [expose _ he,ih]; ring

private lemma prob_mono (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ E ⊆ S, P E → Q E) : prob p S P ≤ prob p S Q := by
  apply sum_le_sum
  intro E hE
  obtain ⟨hl,hu⟩ := hp
  have := sub_nonneg.mpr hu
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := h E (mem_powerset.mp hE)
  split_ifs <;> norm_num
  grind

private lemma prob_nn (hp : p ∈ Set.Icc (0 : ℝ) 1) (S : H n) (P : H n → Prop) :
    0 ≤ prob p S P := by
  obtain ⟨hl,hu⟩ := hp
  have := sub_nonneg.mpr hu
  exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (by split <;> norm_num)

private lemma prob_or (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {A B : H n → Prop} {a b : ℝ} (h : ∀ E ⊆ S, P E → A E ∨ B E)
    (ha : prob p S A ≤ a) (hb : prob p S B ≤ b) : prob p S P ≤ a+b := by
  refine le_trans ?_ (add_le_add ha hb)
  unfold prob
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro E hE
  obtain ⟨hl,hu⟩ := hp
  have := sub_nonneg.mpr hu
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := h E (mem_powerset.mp hE)
  split_ifs <;> norm_num
  grind

private lemma prob_many {α : Type} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (I : Finset α) (Q : α → H n → Prop) {a c : ℝ}
    (h : ∀ E ⊆ S, P E → ∃ i ∈ I, Q i E)
    (hc : (I.card : ℝ) ≤ c) (ha : 0 ≤ a)
    (hq : ∀ i ∈ I, prob p S (Q i) ≤ a) : prob p S P ≤ c*a := by
  refine le_trans (b := ∑ i ∈ I, prob p S (Q i)) ?_
    ((sum_le_card_nsmul _ _ _ hq).trans (by simpa using mul_le_mul_of_nonneg_right hc ha))
  unfold prob
  rw [sum_comm (s := I)]
  apply sum_le_sum
  intro E hE
  obtain ⟨hl,hu⟩ := hp
  have := sub_nonneg.mpr hu
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split
  next hh =>
    obtain ⟨i,hi,hq⟩ := h E (mem_powerset.mp hE) hh
    exact le_trans (by simp [hq]) (single_le_sum
      (f := fun i => if Q i E then (1:ℝ) else 0) (fun _ _ => by split <;> norm_num) hi)
  next => exact sum_nonneg fun _ _ => by split <;> norm_num

private lemma prob_hit (p : ℝ) {e : V n} (he : e ∈ S)
    (P : H n → Prop) :
    prob p S (fun E => e ∈ E ∧ P (E.erase e)) = p * prob p (S.erase e) P := by
  have eq := expose e (notMem_erase e S) p (fun E => e ∈ E ∧ P (E.erase e))
  rw [insert_erase he] at eq
  rw [eq]
  have hz : prob p (S.erase e) (fun E => e ∈ E ∧ P (E.erase e)) = 0 := by
    refine sum_eq_zero fun E hE => ?_
    have hn : e ∉ E := fun h => notMem_erase e S (mem_powerset.mp hE h)
    simp [hn]
  rw [hz,mul_zero,zero_add]
  congr 1
  apply sum_congr rfl
  intro E hE
  have hn : e ∉ E := fun h => notMem_erase e S (mem_powerset.mp hE h)
  simp [erase_insert hn]

private lemma win_eq (n s m b : ℕ) (p : ℝ) :
    winProbability n s m b p = prob p ((univ : V n).powersetCard s)
      (fun E => makerWins E m b n univ ∅) := by
  unfold winProbability prob
  rw [sum_filter]
  simp [mul_ite]


-- Expose an edge through a prescribed set A. Charge its inclusion once, then
-- continue on the product space with that edge removed.
private lemma through (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ e ∈ S, e.card = m+2) (A : V n) (d : ℕ) (hd : A.card + d = m+2)
    (Q : V n → H n → Prop) {a c : ℝ} (ha : 0 ≤ a)
    (hc : (n.choose d : ℝ)*p ≤ c)
    (h : ∀ E ⊆ S, P E → ∃ e ∈ E, A ⊆ e ∧ Q e (E.erase e))
    (hq : ∀ e ∈ S, A ⊆ e → prob p (S.erase e) (Q e) ≤ a) : prob p S P ≤ c*a := by
  let I := S.filter fun e => A ⊆ e
  have hi : I.card ≤ n.choose d := by
    have hu : I.card ≤ ((univ : V n).powersetCard d).card := by
      apply card_le_card_of_injOn (fun e => e \ A)
      · intro e he
        obtain ⟨he,h⟩ := mem_filter.mp he
        exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_sdiff_of_subset h,hs e he]; omega⟩
      · intro e he f hf h
        have h1 := (mem_filter.mp he).2
        have h2 := (mem_filter.mp hf).2
        change e \ A = f \ A at h
        rw [← union_sdiff_of_subset h1, h, union_sdiff_of_subset h2]
    simpa using hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc ha)
  rw [mul_assoc]
  refine prob_many hp I (fun e E => e ∈ E ∧ Q e (E.erase e)) ?_
    (by exact_mod_cast hi) (mul_nonneg hp.1 ha) ?_
  · intro E hE he
    obtain ⟨e,he,hA,hQ⟩ := h E hE he
    exact ⟨e,mem_filter.mpr ⟨hE he,hA⟩,he,hQ⟩
  · intro e he
    obtain ⟨he,hA⟩ := mem_filter.mp he
    rw [prob_hit p he]
    exact mul_le_mul_of_nonneg_left (hq e he hA) hp.1

private def Collision (m i : ℕ) (T : V n) (v : Fin n) (E : H n) : Prop :=
  ∃ e ∈ E, v ∈ e ∧ ∃ w ∈ T.erase v, w ∈ e ∧
    (i = 0 ∨ (∃ z ∈ (T.erase v).erase w, z ∈ e) ∨ ∃ u ∈ T ∪ e, Trail m 0 (E.erase e) (T ∪ e) u)

private lemma trail_bound {q : ℝ} {i : ℕ} (hi : i ≤ 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : (n.choose (m+1) : ℝ)*p ≤ q / (m+1 : ℝ))
    (f g : ℕ → ℝ) (hf : Monotone f) (hn : ∀ k, 0 ≤ f k)
    (hfg : ∀ k, q * f (k+(m+2)) + g k ≤ f k)
    (hc : ∀ (S : H n), (∀ e ∈ S, e.card = m+2) → ∀ T v, prob p S (Collision m i T v) ≤ g T.card)
    (hs : ∀ e ∈ S, e.card = m+2) (T : V n) (v : Fin n) :
    prob p S (fun E => Trail m i E T v) ≤ f T.card := by
  induction S using Finset.strongInductionOn generalizing T v with
  | _ S ih =>
    let Q := fun (e : V n) (E : H n) => ∃ w ∈ e.erase v, Trail m i E (T ∪ e) w
    let A := fun E : H n => ∃ e ∈ E, v ∈ e ∧ Q e (E.erase e)
    refine le_trans (prob_or hp (A := A) ?_ ?_ (hc S hs T v)) (hfg _)
    · intro E _ h
      obtain ⟨e,he,hv,h|h⟩ := advance hi h
      · exact Or.inl ⟨e,he,hv,h⟩
      · exact Or.inr ⟨e,he,hv,h⟩
    · have eq : q * f (T.card+(m+2)) = q / (m+1:ℝ) * ((m+1:ℝ) * f (T.card+(m+2))) := by
        field_simp
      rw [eq]
      refine through hp hs {v} (m+1) (by simp; omega) Q
        (mul_nonneg (by positivity) (hn _)) hq ?_ ?_
      · simp [A]
      · intro e he hv
        have hve := singleton_subset_iff.mp hv
        refine prob_many hp (e.erase v) (fun w E => Trail m i E (T ∪ e) w)
          (fun _ _ h => h) ?_ (hn _) ?_
        · rw [card_erase_of_mem hve,hs e he]
          simp
        · intro w _
          exact (ih _ (erase_ssubset he) (fun e' he' => hs _ (mem_erase.mp he').2)
            (T ∪ e) w).trans (hf ((card_union_le _ _).trans (by rw [hs e he])))

private lemma fixed_hit (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ e ∈ S, e.card = m+2) (A : V n) (d : ℕ) (hd : A.card + d = m+2)
    {c : ℝ} (hc : (n.choose d : ℝ)*p ≤ c)
    (h : ∀ E ⊆ S, P E → ∃ e ∈ E, A ⊆ e) : prob p S P ≤ c := by
  refine le_trans (through hp hs A d hd (fun _ _ => True) zero_le_one hc ?_ ?_) (mul_one c).le
  · simpa using h
  · intro e _ _
    exact (prob_all _ _).le

private lemma first_cost (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ e ∈ S, e.card = m+2)
    {c : ℝ} (hc : (n.choose m : ℝ)*p ≤ c) (hn : 0 ≤ c) (T : V n) (v : Fin n) :
    prob p S (Collision m 0 T v) ≤ T.card*c := by
  refine prob_many hp (T.erase v) (fun w E => ∃ e ∈ E, v ∈ e ∧ w ∈ e) ?_
    (by exact_mod_cast card_erase_le) hn ?_
  · rintro E _ ⟨e,he,hv,w,hw,hwe,_⟩
    exact ⟨w,hw,e,he,hv,hwe⟩
  · intro w hw
    have := (mem_erase.mp hw).1
    refine fixed_hit hp hs {w,v} m (by simp [this]; omega) hc ?_
    rintro E _ ⟨e,he,hv,hwe⟩
    exact ⟨e,he,insert_subset hwe (singleton_subset_iff.mpr hv)⟩

private lemma second_cost (hm : 0 < m) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ e ∈ S, e.card = m+2)
    {c d : ℝ} (hc : (n.choose m : ℝ)*p ≤ c) (hn : 0 ≤ c)
    (hd : (n.choose (m-1) : ℝ)*p ≤ d) (hdn : 0 ≤ d)
    (f : ℕ → ℝ) (hf : Monotone f) (hfn : ∀ k, 0 ≤ f k)
    (h0 : ∀ (R : H n), (∀ e ∈ R, e.card = m+2) → ∀ T v,
      prob p R (fun E => Trail m 0 E T v) ≤ f T.card)
    (T : V n) (v : Fin n) :
    prob p S (Collision m 1 T v) ≤
      T.card * (T.card*d + c * ((↑(T.card+(m+2)) : ℝ)*f (T.card+(m+2)))) := by
  let A := fun (w : Fin n) (E : H n) =>
    ∃ z ∈ (T.erase v).erase w, ∃ e ∈ E, v ∈ e ∧ w ∈ e ∧ z ∈ e
  let Q := fun (e : V n) (E : H n) => ∃ u ∈ T ∪ e, Trail m 0 E (T ∪ e) u
  let B := fun (w : Fin n) (E : H n) => ∃ e ∈ E, v ∈ e ∧ w ∈ e ∧ Q e (E.erase e)
  have := hfn (T.card+(m+2))
  refine prob_many hp (T.erase v) (fun w E => A w E ∨ B w E) ?_
    (by exact_mod_cast card_erase_le) (by positivity) ?_
  · rintro E _ ⟨e,he,hv,w,hw,hwe,h|⟨z,hz,hze⟩|h⟩
    · contradiction
    · exact ⟨w,hw,Or.inl ⟨z,hz,e,he,hv,hwe,hze⟩⟩
    · exact ⟨w,hw,Or.inr ⟨e,he,hv,hwe,h⟩⟩
  intro w hw
  have hwv := (mem_erase.mp hw).1
  refine prob_or hp (A := A w) (B := B w) (fun _ _ h => h) ?_ ?_
  · refine prob_many hp ((T.erase v).erase w)
      (fun z E => ∃ e ∈ E, v ∈ e ∧ w ∈ e ∧ z ∈ e) (fun _ _ h => h)
      (by exact_mod_cast (card_erase_le.trans (card_erase_le : (T.erase v).card ≤ T.card))) hdn ?_
    intro z hz
    simp only [mem_erase] at hz
    refine fixed_hit hp hs {z,w,v} (m-1) (by simp [hz.1,hz.2.1,hwv]; omega) hd ?_
    rintro E _ ⟨e,he,hv,hwe,hze⟩
    exact ⟨e,he,insert_subset hze (insert_subset hwe (singleton_subset_iff.mpr hv))⟩
  · refine through hp hs {w,v} m (by simp [hwv]; omega) Q (by positivity) hc ?_ ?_
    · rintro E _ ⟨e,he,hv,hwe,hQ⟩
      exact ⟨e,he,insert_subset hwe (singleton_subset_iff.mpr hv),hQ⟩
    intro e he _
    have hl := (card_union_le T e).trans (show T.card + e.card ≤ T.card + (m+2) by rw [hs e he])
    refine prob_many hp (T ∪ e) (fun u E => Trail m 0 E (T ∪ e) u)
      (fun _ _ h => h) (by exact_mod_cast hl) (hfn _) ?_
    intro u _
    exact (h0 _ (fun _ he' => hs _ (mem_erase.mp he').2) _ _).trans (hf hl)


-- Linear and cubic bounds absorb the cost of choosing old vertices at collisions.
-- They are divided by n and by n squared respectively in the probability estimates.
private lemma weights {q x : ℝ} (hq : 0 < q) (hl : q < 1) (hx : 0 < x) (m : ℕ) :
    ∃ a c K : ℝ, 0 < a ∧ 0 < c ∧ 0 < K ∧
      ∀ k : ℕ, q * (a * ((↑(k+(m+2)) : ℝ) + K)) + k*x ≤ a*(k+K) ∧
        q * (c * ((↑(k+(m+2)) : ℝ)+K)^3) +
          k * (k*x + x * ((↑(k+(m+2)) : ℝ)*(a*((↑(k+(m+2)) : ℝ)+K)))) ≤ c*(k+K)^3 := by
  have he : ∀ᶠ r : ℝ in 𝓝 1, q*r^3 < 1 :=
    (show Continuous (fun r : ℝ => q*r^3) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hl : q*(1:ℝ)^3 < 1))
  obtain ⟨r,hr,hq'⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  have hr0 : 0 < r := by linarith
  let K := 1 + ((m:ℝ)+2)/(r-1)
  have hk : 1 ≤ K := by
    have := sub_pos.mpr hr
    exact le_add_of_nonneg_right (by positivity)
  have hk0 : 0 < K := by linarith
  have hqr : q*r < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (show r ≤ r^3 by simpa using pow_le_pow_right₀ hr.le (show 1 ≤ 3 by decide)) hq.le) hq'
  let a := x / (1 - q*r)
  let c := (x+x*a*r^2)/(1-q*r^3)
  have ha : 0 < a := div_pos hx (sub_pos.mpr hqr)
  have hc : 0 < c := div_pos (by positivity) (sub_pos.mpr hq')
  refine ⟨a,c,K,ha,hc,hk0,fun k => ?_⟩
  let t := (k:ℝ)+K
  let u := (↑(k+(m+2)) : ℝ)+K
  have ht : 1 ≤ t := hk.trans (le_add_of_nonneg_left (by positivity))
  have ht0 : 0 < t := by linarith
  have hkt : (k:ℝ) ≤ t := le_add_of_nonneg_right hk0.le
  have hu : u ≤ r*t := by
    have hK : (K-1)*(r-1) = (m:ℝ)+2 := by
      unfold K
      rw [add_sub_cancel_left,div_mul_cancel₀ _ (by linarith)]
    dsimp [u,t]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (Nat.cast_nonneg (α := ℝ) k)]
  have hu0 : 0 ≤ u := by unfold u; positivity
  have hae : a * (1-q*r) = x := div_mul_cancel₀ _ (by linarith)
  have hce : c * (1-q*r^3) = x+x*a*r^2 := div_mul_cancel₀ _ (by linarith)
  constructor
  · calc
      _ ≤ q * (a * (r*t)) + t*x := by gcongr
      _ = a*t := by linear_combination -t * hae
  · have hut : (↑(k+(m+2)) : ℝ) ≤ r*t :=
      (le_add_of_nonneg_right hk0.le).trans hu
    have hkt' : (k:ℝ) ≤ t^2 := hkt.trans (by nlinarith)
    calc
      _ ≤ q * (c * (r*t)^3) + t * (t^2*x + x * ((r*t)*(a*(r*t)))) := by
        exact add_le_add (by gcongr) (mul_le_mul hkt
          (add_le_add (mul_le_mul_of_nonneg_right hkt' hx.le) (by gcongr))
          (by positivity) ht0.le)
      _ = c*t^3 := by linear_combination -t^3 * hce

private lemma rates (hm : 0 < m) {x : ℝ} (hx : 0 < x) (hn : 0 < n)
    (he : p = x / (n:ℝ)^(m+1)) :
    (n.choose (m+1) : ℝ)*p ≤ x / (m.factorial:ℝ) / (m+1:ℝ) ∧
    (n.choose m : ℝ)*p ≤ x/n ∧
    (n.choose (m-1) : ℝ)*p ≤ x/(n:ℝ)^2 := by
  subst p
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h (k : ℕ) : (n.choose k : ℝ) ≤ (n:ℝ)^k := by
    refine le_trans (Nat.choose_le_pow_div k n) (div_le_self (by positivity) ?_)
    exact_mod_cast Nat.factorial_pos k
  refine ⟨?_,?_,?_⟩
  · apply le_trans (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity))
    rw [Nat.factorial_succ]
    push_cast
    apply le_of_eq
    field_simp
  · apply le_trans (mul_le_mul_of_nonneg_right (h _) (by positivity))
    rw [pow_succ]
    apply le_of_eq
    field_simp
  · apply le_trans (mul_le_mul_of_nonneg_right (h _) (by positivity))
    rw [show m+1=m-1+2 by omega, pow_add]
    apply le_of_eq
    field_simp

theorem subcritical (hm : 0 < m) (hb : m ≤ b) {x : ℝ} (hx : 0 < x)
    (hxm : x < (m.factorial : ℝ)) :
    Tendsto (fun n : ℕ => winProbability n (m+2) m b (x / (n:ℝ)^(m+2-1))) atTop (𝓝 0) := by
  let q := x / (m.factorial:ℝ)
  have hf : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  obtain ⟨a,c,K,ha,hc,hK,hstep⟩ := weights (show 0 < q by unfold q; positivity)
    ((div_lt_one hf).mpr hxm) hx m
  have ht (r : ℝ) (k : ℕ) (hk : k ≠ 0) :
      Tendsto (fun n : ℕ => r/(n:ℝ)^k) atTop (𝓝 0) :=
    ((tendsto_pow_atTop hk).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop r
  have hev := (ht x (m+1) (by omega)).eventually (ge_mem_nhds zero_lt_one)
  have hu := ht (c*(1+K)^3) 1 one_ne_zero
  have hh : ∀ᶠ n : ℕ in atTop, winProbability n (m+2) m b (x/(n:ℝ)^(m+2-1))
      ∈ Set.Icc (0:ℝ) (c*(1+K)^3 / (n:ℝ)^1) := by
    filter_upwards [hev,eventually_gt_atTop 0] with n hn hn'
    let p := x/(n:ℝ)^(m+1)
    have hp : p ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold p; positivity,hn⟩
    rw [win_eq,show m+2-1=m+1 by omega]
    refine ⟨prob_nn hp _ _,?_⟩
    obtain ⟨hq,h1,h2⟩ := rates hm hx hn' (rfl : p = _)
    let f := fun k : ℕ => a*((k:ℝ)+K)/n
    let g := fun k : ℕ => c*((k:ℝ)+K)^3/(n:ℝ)^2
    have hfm : Monotone f := by intro i j hij; unfold f; gcongr
    have hgm : Monotone g := by intro i j hij; unfold g; gcongr
    have hfn (k) : 0 ≤ f k := by unfold f; positivity
    have hgn (k) : 0 ≤ g k := by unfold g; positivity
    have ht0 (S : H n) (hs : ∀ e ∈ S, e.card = m+2) (T : V n) (v : Fin n) :
        prob p S (fun E => Trail m 0 E T v) ≤ f T.card := by
      refine trail_bound (by decide) hp hq f (fun k => k*(x/n)) hfm hfn ?_
        (fun _ hs => first_cost hp hs h1 (by positivity)) hs T v
      intro k
      unfold f
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (hstep k).1 (Nat.cast_nonneg (α := ℝ) n))
      ring
    have ht1 (S : H n) (hs : ∀ e ∈ S, e.card = m+2) (T : V n) (v : Fin n) :
        prob p S (fun E => Trail m 1 E T v) ≤ g T.card := by
      refine trail_bound (by decide) hp hq g
        (fun k => k*(k*(x/(n:ℝ)^2) + x/n * ((↑(k+(m+2)):ℝ)*f (k+(m+2)))))
        hgm hgn ?_ (fun _ hs => second_cost hm hp hs h1 (by positivity) h2 (by positivity)
          f hfm hfn ht0) hs T v
      intro k
      unfold g f
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (hstep k).2 (sq_nonneg (n:ℝ)))
      ring
    have hs (e) (he : e ∈ (univ : V n).powersetCard (m+2)) := (mem_powersetCard.mp he).2
    refine le_trans (prob_many hp (univ : V n) (fun v E => Trail m 1 E {v} v)
      (fun E hE hw => ?_) (show ((univ : V n).card:ℝ) ≤ n by simp) (hgn 1) ?_) ?_
    · obtain ⟨v,hv⟩ := start_trail (fun e he => hs e (hE he)) hb hw
      exact ⟨v,mem_univ _,hv⟩
    · intro v _
      simpa only [card_singleton] using ht1 _ hs {v} v
    · simp only [g,Nat.cast_one,pow_one]
      apply le_of_eq
      field_simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2)


-- A fork of positive depth can be played at one vertex to leave two disjoint
-- forks of smaller depth. A finished fork can be completed in a single turn.
private inductive Fork (E : H n) (m : ℕ) : V n → ℕ → V n → Prop
  | finish {C U d} (e : V n) (he : e ∈ E) (W : V n) (hw : W ⊆ U)
      (hc : W.card ≤ m) (hs : e ⊆ C ∪ W) : Fork E m C d U
  | split {C U d} (v : Fin n) (hv : v ∈ U) (X Y : V n)
      (hx : X ⊆ U.erase v) (hy : Y ⊆ U.erase v) (hd : Disjoint X Y)
      (hX : Fork E m (insert v C) d X) (hY : Fork E m (insert v C) d Y) :
      Fork E m C (d+1) U

variable {E : H n} {C U W X Y : V n} {d k l : ℕ}

private lemma Fork.enlarge {D : V n} (h : Fork E m C d U) (hc : C ⊆ D) :
    Fork E m D d U := by
  induction h generalizing D with
  | finish e he W hw hcard hs =>
    exact .finish e he W hw hcard (hs.trans (union_subset_union hc (Subset.refl _)))
  | split v hv X Y hx hy hd _ _ ih ih' =>
    exact .split v hv X Y hx hy hd (ih (insert_subset_insert v hc)) (ih' (insert_subset_insert v hc))

private inductive Pack (P : V n → Prop) : ℕ → V n → Prop
  | nil (U : V n) : Pack P 0 U
  | cons {k : ℕ} {U : V n} (X Y : V n) (hx : X ⊆ U) (hy : Y ⊆ U) (hd : Disjoint X Y)
      (hp : P X) (hq : Pack P k Y) : Pack P (k+1) U

variable {P₁ P₂ : V n → Prop}

private lemma Pack.map (h : Pack P₁ k U) (f : ∀ X, P₁ X → P₂ X) : Pack P₂ k U := by
  induction h with
  | nil => exact .nil _
  | cons X Y hx hy hd h _ ih => exact .cons X Y hx hy hd (f _ h) ih

private lemma Pack.weaken (h : Pack P₁ k U) (hw : U ⊆ W) (hl : l ≤ k) :
    Pack P₁ l W := by
  induction h generalizing l W with
  | nil => rw [show l = 0 by omega]; exact .nil _
  | cons X Y hx hy hd h _ ih =>
    cases l with
    | zero => exact .nil _
    | succ l => exact .cons X Y (hx.trans hw) (hy.trans hw) hd h (ih (Subset.refl _) (by omega))

private lemma Pack.add (h : Pack P₁ k U) (h' : Pack P₁ l W) (hd : Disjoint U W) :
    Pack P₁ (k+l) (U ∪ W) := by
  induction h with
  | nil => rw [zero_add]; exact h'.weaken subset_union_right le_rfl
  | @cons k U X Y hx hy hxy hp _ ih =>
    rw [Nat.succ_add]
    exact .cons X (Y ∪ W) (hx.trans subset_union_left) (union_subset_union hy (Subset.refl _))
      (disjoint_union_right.mpr ⟨hxy,hd.mono_left hx⟩) hp (ih (hd.mono_left hy))

private lemma Pack.removeOne (h : Pack P₁ k U) (v : Fin n) :
    Pack P₁ (k-1) (U.erase v) := by
  induction h with
  | nil => exact .nil _
  | @cons k U X Y hx hy hd hp hq ih =>
    rw [Nat.add_sub_cancel]
    by_cases hv : v ∈ X
    · exact hq.weaken (by
        intro w hw
        exact mem_erase.mpr
          ⟨by rintro rfl; exact disjoint_left.mp hd hv hw,hy hw⟩) le_rfl
    cases k with
    | zero => exact .nil _
    | succ k =>
      exact .cons X (Y.erase v) (by grind) (erase_subset_erase _ hy)
        (hd.mono_right (erase_subset _ _)) hp ih

private lemma Pack.remove (h : Pack P₁ k U) (B : V n) :
    Pack P₁ (k-B.card) (U \ B) := by
  induction B using Finset.induction_on with
  | empty => simpa
  | @insert v B hv ih =>
    rw [card_insert_of_notMem hv,← Nat.sub_sub,show U \ insert v B = (U \ B).erase v by ext; simp; grind]
    exact ih.removeOne v

private def Ready (E : H n) (m : ℕ) (C U : V n) : Prop :=
  ∃ e ∈ E, ∃ W ⊆ U, W.card ≤ m ∧ e ⊆ C ∪ W

private lemma fire (h : Pack (Fork E m C (d+1)) (l+k) U) (hn : ¬ Ready E m C U) :
    ∃ M X Y : V n, M ⊆ U ∧ M.card = l ∧ X ⊆ U \ M ∧ Y ⊆ U \ M ∧ Disjoint X Y ∧
      Pack (Fork E m (C ∪ M) d) (2*l) X ∧ Pack (Fork E m (C ∪ M) (d+1)) k Y := by
  induction l generalizing U with
  | zero =>
    rw [zero_add] at h
    exact ⟨∅,∅,U,by simp,by simp,by simp,by simp,by simp,by rw [mul_zero]; exact .nil _,by simpa⟩
  | succ l ih =>
    rw [Nat.succ_add] at h
    cases h with
    | cons A B ha hb hd hf hq =>
      obtain ⟨M,X,Y,hm,hc,hx,hy,hxy,hX,hY⟩ := ih hq
        (fun ⟨e,he,W,hw,hh,hs⟩ => hn ⟨e,he,W,hw.trans hb,hh,hs⟩)
      cases hf with
      | finish e he W hw hh hs => exact (hn ⟨e,he,W,hw.trans ha,hh,hs⟩).elim
      | split v hv L R hl hr hlr hL hR =>
        have hvb : v ∉ B := disjoint_left.mp hd hv
        have hvm : v ∉ M := fun hh => hvb (hm hh)
        have hla := hl.trans (erase_subset _ _)
        have hra := hr.trans (erase_subset _ _)
        have hxb := hx.trans sdiff_subset
        have hyb := hy.trans sdiff_subset
        have hsub : C ∪ M ⊆ C ∪ insert v M := by grind
        have hins : insert v C ⊆ C ∪ insert v M := by grind
        have hlb := hd.mono_left hla
        have hrb := hd.mono_left hra
        refine ⟨insert v M,L ∪ (R ∪ X),Y,by grind,by rw [card_insert_of_notMem hvm,hc],
          ?_,by grind,?_,?_,hY.map (fun _ f => f.enlarge hsub)⟩
        · apply union_subset
          · clear * - ha hl hlb hm
            simp only [disjoint_left] at hlb
            grind
          apply union_subset
          · clear * - ha hr hrb hm
            simp only [disjoint_left] at hrb
            grind
          clear * - hx hb hvb
          grind
        · exact disjoint_union_left.mpr ⟨hlb.mono_right hyb,
            disjoint_union_left.mpr ⟨hrb.mono_right hyb,hxy⟩⟩
        · rw [show 2*(l+1)=2*l+1+1 by omega]
          exact .cons L (R ∪ X) subset_union_left subset_union_right
            (disjoint_union_right.mpr ⟨hlr,hlb.mono_right hxb⟩) (hL.enlarge hins)
            (.cons R X subset_union_left subset_union_right (hrb.mono_right hxb)
              (hR.enlarge hins) (hX.map (fun _ f => f.enlarge hsub)))


private lemma won (h : ∃ e ∈ E, e ⊆ C) (t : ℕ) (U : V n) : makerWins E m b t U C := by
  induction t generalizing C U with
  | zero => rw [makerWins]; exact h
  | succ t ih =>
    rw [makerWins]
    obtain ⟨M,_,hm,hc⟩ := exists_subsuperset_card_eq (empty_subset U)
      (show (∅ : V n).card ≤ min m U.card by simp) (min_le_right _ _)
    obtain ⟨e,he,h⟩ := h
    exact ⟨M,hm,hc,fun _ _ _ => ih ⟨e,he,h.trans subset_union_left⟩ _⟩

private lemma ready_win {t : ℕ} (ht : U.card ≤ t) (h : Ready E m C U) :
    makerWins E m b t U C := by
  obtain ⟨e,he,W,hw,hc,hs⟩ := h
  cases t with
  | zero =>
    have hu := card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)
    have hw' := subset_empty.mp (hu ▸ hw : W ⊆ ∅)
    exact won ⟨e,he,by simpa [hw'] using hs⟩ _ _
  | succ t =>
    rw [makerWins]
    obtain ⟨M,hwm,hm,hc⟩ := exists_subsuperset_card_eq hw
      (le_min hc (card_le_card hw)) (min_le_right _ _)
    exact ⟨M,hm,hc,fun _ _ _ => won ⟨e,he,hs.trans (union_subset_union (Subset.refl _) hwm)⟩ _ _⟩

-- Move on m disjoint forks at once. Among the 2m new forks and those already
-- saved, at most b are spoiled. Each round therefore saves at least one more.
private lemma stage (hm : 0 < m) (hb : b < 2*m) (d N : ℕ)
    (base : ∀ (C U : V n) (t : ℕ), U.card ≤ t → Pack (Fork E m C d) N U →
      makerWins E m b t U C)
    (r k t : ℕ) (he : r+k = N) (ht : U.card ≤ t) (hx : X ⊆ U) (hy : Y ⊆ U)
    (hd : Disjoint X Y) (hX : Pack (Fork E m C d) k X)
    (hY : Pack (Fork E m C (d+1)) ((m+b)*r) Y) : makerWins E m b t U C := by
  induction r generalizing C U X Y k t with
  | zero => exact base C U t ht (hX.weaken hx (by omega))
  | succ r ih =>
    by_cases h : Ready E m C U
    · exact ready_win ht h
    rw [Nat.mul_succ,show (m+b)*r+(m+b)=m+((m+b)*r+b) by omega] at hY
    obtain ⟨M,L,R,hM,hc,hl,hr,hlr,hL,hR⟩ := fire hY
      (fun ⟨e,he,W,hw,hh,hs⟩ => h ⟨e,he,W,hw.trans hy,hh,hs⟩)
    have hmu := hM.trans hy
    have hu := card_le_card hmu
    cases t with
    | zero => omega
    | succ t =>
      rw [makerWins]
      refine ⟨M,hmu,by omega,?_⟩
      intro B hB hBc
      have hbb : B.card ≤ b := by omega
      have hxl := hd.mono_right (hl.trans sdiff_subset)
      have hxr := hd.mono_right (hr.trans sdiff_subset)
      have hxm := hd.mono_right hM
      have hh := ((hX.map (P₂ := Fork E m (C ∪ M) d)
        (fun _ f => f.enlarge subset_union_left)).add hL hxl).remove B
      have hsub : X ∪ L ⊆ U \ M := by
        simp only [disjoint_left] at hxm
        grind
      have hsub' : R ⊆ U \ M := by grind
      refine ih (k+1) t (by omega) ?_
        (show (X ∪ L) \ B ⊆ (U \ M) \ B by grind)
        (show R \ B ⊆ (U \ M) \ B by grind)
        ((disjoint_union_left.mpr ⟨hxr,hlr⟩).mono sdiff_subset sdiff_subset)
        (hh.weaken (Subset.refl _) (by omega)) ((hR.remove B).weaken (Subset.refl _) (by omega))
      have hh' := card_le_card (show (U \ M) \ B ⊆ U \ M from sdiff_subset)
      rw [card_sdiff_of_subset hmu] at hh'
      omega

private lemma force_win (hm : 0 < m) (hb : b < 2*m) (d : ℕ) (C U : V n) (t : ℕ)
    (ht : U.card ≤ t) (h : Pack (Fork E m C d) ((m+b)^d) U) : makerWins E m b t U C := by
  induction d generalizing C U t with
  | zero =>
    rw [pow_zero] at h
    cases h with
    | cons X Y hx _ _ hf _ =>
      cases hf with
      | finish e he W hw hc hs => exact ready_win ht ⟨e,he,W,hw.trans hx,hc,hs⟩
  | succ d ih =>
    rw [pow_succ'] at h
    exact stage hm hb d _ ih _ 0 t (by simp) ht (empty_subset _) (Subset.refl _)
      (by simp) (.nil _) h


-- The support of a route excludes its endpoints. Cutting near the middle
-- converts a route of length at most 2^d into a fork of depth d.
private inductive Route (E : H n) (m : ℕ) : Fin n → Fin n → ℕ → V n → Prop
  | one {a z : Fin n} {W : V n} (he : insert a (insert z W) ∈ E) (hw : W.card ≤ m) :
      Route E m a z 1 W
  | step {a y z : Fin n} {U W : V n} {k : ℕ} (h : Route E m a y k U)
      (he : insert y (insert z W) ∈ E) (hw : W.card ≤ m)
      (hy : y ∉ U) (hy' : y ∉ W) (hd : Disjoint U W) :
      Route E m a z (k+1) (insert y (U ∪ W))

variable {a z : Fin n}

private lemma Route.pos (h : Route E m a z k U) : 0 < k := by cases h <;> omega

private lemma Route.cut (h : Route E m a z k U) (hl : 0 < l) (hk : l < k) :
    ∃ y ∈ U, ∃ X Y : V n, X ⊆ U.erase y ∧ Y ⊆ U.erase y ∧ Disjoint X Y ∧
      Route E m a y l X ∧ Route E m y z (k-l) Y := by
  induction h with
  | one => omega
  | @step y z U W k h he hw hy hy' hd ih =>
    by_cases hkl : l = k
    · subst l
      rw [show k+1-k=1 by omega]
      exact ⟨y,mem_insert_self _ _,U,W,by grind,by grind,hd,h,.one he hw⟩
    obtain ⟨x,hx,X,Y,hX,hY,hxy,hL,hR⟩ := ih (by omega)
    have hxu := hX.trans (erase_subset _ _)
    have hyu := hY.trans (erase_subset _ _)
    have hxw := disjoint_left.mp hd hx
    rw [show k+1-l=k-l+1 by omega]
    refine ⟨x,by grind,X,insert y (Y ∪ W),by grind,by grind,?_,hL,
      .step hR he hw (fun h => hy (hyu h)) hy' (hd.mono_left hyu)⟩
    exact disjoint_insert_right.mpr ⟨fun h => hy (hxu h),
      disjoint_union_right.mpr ⟨hxy,hd.mono_left hxu⟩⟩

private lemma Route.play (h : Route E m a z k U) (ha : a ∈ C) (hz : z ∈ C)
    (hk : k ≤ 2^d) : Fork E m C d U := by
  induction d generalizing a z C k U with
  | zero =>
    cases h with
    | one he hw => exact .finish _ he _ (Subset.refl _) hw (by grind)
    | step h => have := h.pos; omega
  | succ d ih =>
    by_cases hs : k ≤ 2^d
    · cases h with
      | one he hw => exact .finish _ he _ (Subset.refl _) hw (by grind)
      | @step y z U W k' h he hw hy hy' hd =>
        exact .split y (mem_insert_self _ _) U W (by grind) (by grind) hd
          (ih h (mem_insert_of_mem ha) (mem_insert_self _ _) (by omega))
          (.finish _ he _ (Subset.refl _) hw (by grind))
    obtain ⟨y,hy,X,Y,hx,hy',hd,hL,hR⟩ := h.cut (by positivity) (lt_of_not_ge hs)
    rw [pow_succ] at hk
    exact .split y hy X Y hx hy' hd (ih hL (mem_insert_of_mem ha) (mem_insert_self _ _) le_rfl)
      (ih hR (mem_insert_self _ _) (mem_insert_of_mem hz) (by omega))


private lemma Fork.more {G : H n} (h : Fork E m C d U) (hg : E ⊆ G) :
    Fork G m C d U := by
  induction h with
  | finish e he W hw hc hs => exact .finish e (hg he) W hw hc hs
  | split v hv X Y hx hy hd _ _ ih ih' => exact .split v hv X Y hx hy hd ih ih'

private lemma Route.more {G : H n} (h : Route E m a z k U) (hg : E ⊆ G) :
    Route G m a z k U := by
  induction h with
  | one he hw => exact .one (hg he) hw
  | step _ he hw hy hy' hd ih => exact .step ih (hg he) hw hy hy' hd

private def TreeAt (E : H n) (m : ℕ) (a : Fin n) (k : ℕ) (U F : V n) : Prop :=
  ∀ y ∈ F, y ∈ U ∧ ∃ W ⊆ U.erase y, Route E m a y k W

private lemma TreeAt.more {G : H n} (h : TreeAt E m a k U X) (hg : E ⊆ G) :
    TreeAt G m a k U X := by
  intro y hy
  obtain ⟨hu,W,hw,hr⟩ := h y hy
  exact ⟨hu,W,hw,hr.more hg⟩

private lemma bridge {A B : V n} {y : Fin n} (hX : TreeAt E m a k A X)
    (hY : TreeAt E m a l B Y) (hx : z ∈ X) (hy : y ∈ Y)
    (hd : Disjoint A B) (hw : Disjoint (A ∪ B) W)
    (hW : W.card ≤ m) (he : insert z (insert y W) ∈ E)
    (hk : k+1 ≤ 2^d) (hl : l ≤ 2^d) :
    Fork E m {a} (d+1) (A ∪ B ∪ W) := by
  obtain ⟨hz,T,ht,hT⟩ := hX z hx
  obtain ⟨hy',R,hr,hR⟩ := hY y hy
  have hw' := disjoint_union_left.mp hw
  have hzw := disjoint_left.mp hw'.1 hz
  have hzb := disjoint_left.mp hd hz
  have hzt : z ∉ T := fun h => (mem_erase.mp (ht h)).1 rfl
  have hza : insert z (T ∪ W) ⊆ A ∪ W := by grind
  have hrd := hr.trans (erase_subset _ _)
  have hbd := disjoint_union_left.mpr ⟨hd,hw'.2.symm⟩
  have hya := disjoint_right.mp hbd hy'
  have hty := hbd.mono hza hrd
  have hL := hT.step he hW hzt hzw (hw'.1.mono_left (ht.trans (erase_subset _ _)))
  exact .split y (by grind) _ _ (by grind) (by grind) hty
    (hL.play (by simp) (by simp) hk) (hR.play (by simp) (by simp) hl)

-- Live records unqueried edges. Holds tracks what remains unqueried outside
-- the vertices used by an exploration. Bell is the one-edge expectation identity.
private def Live (m : ℕ) (S : H n) (U : V n) : Prop :=
  ∀ e : V n, e ⊆ U → e.card = m+2 → e ∈ S

private lemma Live.sub (h : Live m S U) (hw : W ⊆ U) : Live m S W :=
  fun e he => h e (he.trans hw)

private def Holds (S R : H n) (X : V n) : Prop :=
  ∀ e ∈ S, Disjoint e X → e ∈ R

private lemma Holds.live {R : H n} (h : Holds S R X)
    (hs : Live m S U) (hw : W ⊆ U) (hd : Disjoint W X) : Live m R W :=
  fun e he hc => h e (hs _ (he.trans hw) hc) (hd.mono_left he)

private def Bell (p : ℝ) (f : H n → H n → ℝ) : Prop :=
  ∀ (E S : H n) (e : V n), e ∈ S →
    f E S = (1-p)*f E (S.erase e) + p*f (insert e E) (S.erase e)

private def chance (p : ℝ) (P : H n → Prop) (E S : H n) :=
  prob p S (fun D => P (E ∪ D))

private lemma bell_chance (p : ℝ) (P : H n → Prop) : Bell p (chance p P) := by
  intro E S e he
  unfold chance
  have eq := expose e (notMem_erase e S) p (fun D => P (E ∪ D))
  rw [insert_erase he] at eq
  simpa only [union_insert,insert_union] using eq

variable {f : H n → H n → ℝ} {u v : ℝ}

private lemma take_one (hp : p ∈ Set.Icc (0:ℝ) 1) (hf : Bell p f)
    (I : H n) (hi : I ⊆ S)
    (lose : ∀ R : H n, S \ I ⊆ R → u ≤ f E R)
    (win : ∀ e ∈ I, ∀ R : H n, S \ I ⊆ R → u+v ≤ f (insert e E) R) :
    u+v*(1-(1-p)^I.card) ≤ f E S := by
  induction I using Finset.induction_on generalizing S with
  | empty => simpa using lose S sdiff_subset
  | @insert e I he ih =>
    have h := (insert_subset_iff.mp hi).1
    have hI : I ⊆ S.erase e := by grind
    have ht : S \ insert e I = S.erase e \ I := by ext; simp; grind
    rw [ht] at lose win
    have hw := win e (mem_insert_self _ _) _ sdiff_subset
    have hl := ih hI lose (fun e' he' => win e' (mem_insert_of_mem he'))
    rw [hf E S e h,card_insert_of_notMem he,pow_succ]
    exact le_trans (le_of_eq (by ring)) (add_le_add
      (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left hw hp.1))


private def stars (X : V n) (I : H n) : H n :=
  (X ×ˢ I).image (fun t => insert t.1 t.2)

private lemma star_mem {e : V n} {I : H n} :
    e ∈ stars X I ↔ ∃ x ∈ X, ∃ W ∈ I, insert x W = e := by simp [stars]; grind

private lemma star_card {I : H n} (hd : ∀ W ∈ I, Disjoint X W) :
    (stars X I).card = X.card * I.card := by
  unfold stars
  rw [card_image_of_injOn,card_product]
  rintro ⟨x,A⟩ h ⟨y,B⟩ h' he
  obtain ⟨hx,ha⟩ := mem_product.mp h
  obtain ⟨hy,hb⟩ := mem_product.mp h'
  change insert x A = insert y B at he
  have hxB := disjoint_left.mp (hd B hb) hx
  have heq : x = y := (mem_insert.mp (he ▸ mem_insert_self x A : x ∈ insert y B)).resolve_right hxB
  subst y
  have hxA := disjoint_left.mp (hd A ha) hx
  have := congrArg (fun T : V n => T.erase x) he
  simp [erase_insert hxA,erase_insert hxB] at this
  rw [this]

private lemma star_size {I : H n} (hd : ∀ W ∈ I, Disjoint X W)
    (hc : ∀ W ∈ I, W.card = k) {e : V n} (he : e ∈ stars X I) :
    e.card = k+1 := by
  obtain ⟨x,hx,W,hw,rfl⟩ := star_mem.mp he
  rw [card_insert_of_notMem (disjoint_left.mp (hd W hw) hx),hc W hw]

private lemma star_safe {I R : H n} (hh : S \ stars X I ⊆ R) : Holds S R X := by
  refine fun e he hd => hh (mem_sdiff.mpr ⟨he,?_⟩)
  intro h
  obtain ⟨x,hx,W,_,rfl⟩ := star_mem.mp h
  exact disjoint_left.mp hd (mem_insert_self _ _) hx

private lemma grow_tree {F T D : V n} {y : Fin n} {G : H n}
    (ht : TreeAt E m a k U F) (hy : y ∈ F) (hg : E ⊆ G)
    (hT : TreeAt G m a (k+1) (U ∪ T) T)
    (hd : Disjoint (U ∪ T) D) (hc : D.card = m+1) :
    TreeAt (insert (insert y D) G) m a (k+1) (U ∪ (T ∪ D)) (T ∪ D) := by
  intro z hz
  refine ⟨mem_union_right _ hz,?_⟩
  rcases mem_union.mp hz with hz|hz
  · obtain ⟨_,W,hw,hr⟩ := hT z hz
    exact ⟨W,hw.trans (erase_subset_erase _ (by grind)),hr.more (subset_insert _ _)⟩
  obtain ⟨hy,R,hr,hR⟩ := ht y hy
  have hu := (disjoint_union_left.mp hd).1
  have hru := hr.trans (erase_subset _ _)
  have he : insert y (insert z (D.erase z)) ∈ insert (insert y D) G := by rw [insert_erase hz]; simp
  have hzd := disjoint_right.mp hu hz
  exact ⟨_,by grind,(hR.more (hg.trans (subset_insert _ _))).step he
    (by rw [card_erase_of_mem hz,hc]; omega) (fun h => (mem_erase.mp (hr h)).1 rfl)
    (fun h => disjoint_left.mp hu hy (mem_erase.mp h).2) (hu.mono hru (erase_subset _ _))⟩

private lemma exp_step {c β : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hv : 0 ≤ v)
    (hβ : β ≤ 1 - Real.exp (-c*((m:ℝ)+1)))
    (r : ℝ) (j w : ℕ) :
    u+v*(1-Real.exp (c*(r-w)-p*β*(↑(j+1):ℝ))) ≤
      (1-p)*(u+v*(1-Real.exp (c*(r-w)-p*β*j))) +
        p*(u+v*(1-Real.exp (c*(r-(↑(w+(m+1)):ℝ))-p*β*j))) := by
  push_cast
  let t := c*(r-w)-p*β*j
  rw [show c*(r-w)-p*β*(j+1) = t + -(p*β) by unfold t; ring,
    show c*(r-(w+((m:ℝ)+1)))-p*β*j = t + -c*((m:ℝ)+1) by unfold t; ring,
    Real.exp_add,Real.exp_add]
  have h : (1-p)+p*Real.exp (-c*((m:ℝ)+1)) ≤ Real.exp (-(p*β)) := by
    linarith [mul_le_mul_of_nonneg_left hβ hp.1,Real.add_one_le_exp (-(p*β))]
  change _ ≤ (1-p)*(u+v*(1-Real.exp t)) + _
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hv (Real.exp_pos t).le)]

private def optionsAt (F D : V n) (m : ℕ) := stars F (D.powersetCard (m+1))

-- Explore one generation adaptively. Each success adds m+1 unused vertices.
-- The exponential term bounds the probability of missing the target after j queries.
private lemma explore {F D : V n} {c β r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hf : Bell p f) (hv : 0 ≤ v) (hc : 0 < c)
    (hβ : β ≤ 1 - Real.exp (-c*((m:ℝ)+1)))
    (ht : TreeAt E m a k U F) (hd : Disjoint U D)
    (hlose : ∀ G R, E ⊆ G → Holds S R F → u ≤ f G R)
    (hwin : ∀ G R T, E ⊆ G → Holds S R F → T ⊆ D →
      r < (T.card : ℝ) → (T.card : ℝ) ≤ r+(m+1:ℝ) →
      TreeAt G m a (k+1) (U ∪ T) T → u+v ≤ f G R)
    (j : ℕ) (G R : H n) (T : V n) (hg : E ⊆ G) (hr : Holds S R F) (hs : T ⊆ D)
    (hw : (T.card : ℝ) ≤ r+(m+1:ℝ)) (ht' : TreeAt G m a (k+1) (U ∪ T) T)
    (hopt : ∀ L : V n, T ⊆ L → L ⊆ D → (L.card:ℝ) ≤ r →
      j ≤ (optionsAt F (D \ L) m ∩ R).card) :
    u+v*(1-Real.exp (c*(r-T.card)-p*β*j)) ≤ f G R := by
  induction j generalizing G R T with
  | zero =>
    by_cases h : r < T.card
    · exact le_trans (add_le_add_right (mul_le_of_le_one_right hv
        (sub_le_self _ (Real.exp_pos _).le)) _) (hwin _ _ _ hg hr hs h hw ht')
    apply le_trans _ (hlose _ _ hg hr)
    simp only [Nat.cast_zero,mul_zero,sub_zero]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hv
      (sub_nonpos.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hc.le (by linarith)))))
  | succ j ih =>
    by_cases h : r < T.card
    · exact le_trans (add_le_add_right (mul_le_of_le_one_right hv
        (sub_le_self _ (Real.exp_pos _).le)) _) (hwin _ _ _ hg hr hs h hw ht')
    obtain ⟨e,he⟩ := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos j) (hopt T (Subset.refl _) hs (le_of_not_gt h)))
    obtain ⟨he,hR⟩ := mem_inter.mp he
    obtain ⟨y,hy,A,hA,rfl⟩ := star_mem.mp he
    obtain ⟨ha,hac⟩ := mem_powersetCard.mp hA
    have hr' : Holds S (R.erase (insert y A)) F := by
      intro e he hd
      exact mem_erase.mpr ⟨by rintro rfl; exact disjoint_left.mp hd (mem_insert_self _ _) hy,hr _ he hd⟩
    have hopt' (L : V n) (hL : T ⊆ L) (hl : L ⊆ D) (hc' : (L.card:ℝ) ≤ r) :
        j ≤ (optionsAt F (D \ L) m ∩ R.erase (insert y A)).card := by
      have hh := hopt L hL hl hc'
      rw [show optionsAt F (D \ L) m ∩ R.erase (insert y A) =
        (optionsAt F (D \ L) m ∩ R).erase (insert y A) by ext; simp; grind]
      have := card_erase_eq_ite (s := optionsAt F (D \ L) m ∩ R) (a := insert y A)
      split_ifs at this <;> omega
    have hz := ih _ _ _ hg hr' hs hw ht' hopt'
    have hda : Disjoint (U ∪ T) A := disjoint_union_left.mpr
      ⟨hd.mono_right (ha.trans sdiff_subset),disjoint_left.mpr (fun _ hw hw' =>
        (mem_sdiff.mp (ha hw')).2 hw)⟩
    have hta : (T ∪ A).card = T.card + (m+1) := by
      rw [card_union_of_disjoint (disjoint_union_left.mp hda).2,hac]
    have ho := ih _ _ (T ∪ A) (hg.trans (subset_insert _ _)) hr'
      (union_subset hs (ha.trans sdiff_subset)) (by rw [hta]; push_cast; linarith)
      (grow_tree ht hy hg ht' hda hac) (fun L hL => hopt' L (subset_union_left.trans hL))
    rw [hta] at ho
    rw [hf G R _ hR]
    exact (exp_step hp hv hβ r j T.card).trans (add_le_add
      (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left ho hp.1))


-- A lower bound that telescopes over growing generations, including a singleton start.
private def survival (δ : ℝ) (t : ℕ) :=
  Real.exp (-(Real.exp (-δ*t)) / (1-Real.exp (-δ))^2)

private lemma surv_pos (δ : ℝ) (t : ℕ) : 0 < survival δ t := Real.exp_pos _

private lemma surv_le (δ : ℝ) (t : ℕ) : survival δ t ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    (Real.exp_pos _).le) (sq_nonneg _))

private lemma surv_step {δ : ℝ} (hd : 0 < δ) (hk : 0 < k) (hl : k < l) :
    survival δ k ≤ survival δ l * (1-Real.exp (-δ*k)) := by
  let r := Real.exp (-δ)
  let x := Real.exp (-δ*k)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hx : x ≤ r := Real.exp_le_exp.mpr (by
    have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith)
  have hx0 : 0 < x := Real.exp_pos _
  have ht := sub_pos.mpr hr
  have he : Real.exp (-δ*l) ≤ x*r := by
    unfold x r
    rw [← Real.exp_add,Real.exp_le_exp]
    have h : (k:ℝ)+1 ≤ l := by exact_mod_cast hl
    nlinarith
  have hh : Real.exp (-(x/(1-r))) ≤ 1-x := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    calc
      _ ≤ (1-x)*(x/(1-r)+1) := by
        field_simp
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (surv_pos δ l).le)
  unfold survival
  rw [← Real.exp_add,Real.exp_le_exp]
  change -x / (1-r)^2 ≤ -Real.exp (-δ*l)/(1-r)^2 + -(x/(1-r))
  field_simp
  rw [neg_mul] at he
  linarith

private lemma Holds.chain {R G : H n} {T : V n} (h : Holds S R X) (h' : Holds R G Y)
    (hx : X ⊆ T) (hy : Y ⊆ T) : Holds S G T :=
  fun _ he hd => h' _ (h _ he (hd.mono_right hx)) (hd.mono_right hy)

private lemma layer {F D : V n} {c β ρ δ : ℝ} {N : ℕ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hf : Bell p f) (hv : 0 ≤ v) (hc : 0 < c)
    (hβ : β ≤ 1 - Real.exp (-c*((m:ℝ)+1))) (hρ : 1 < ρ)
    (hmean : c*ρ + δ ≤ p*β*(N.choose (m+1)))
    (ht : TreeAt E m a k U F) (hd : Disjoint U D) (hs : Live m S (F ∪ D))
    (hD : N + ρ*(F.card : ℝ) ≤ D.card)
    (hlose : ∀ G R, E ⊆ G → Holds S R F → u ≤ f G R)
    (hwin : ∀ G R T, E ⊆ G → Holds S R F → T ⊆ D →
      ρ*F.card < (T.card : ℝ) → (T.card : ℝ) ≤ ρ*F.card+(m+1:ℝ) →
      TreeAt G m a (k+1) (U ∪ T) T → u+v ≤ f G R) :
    u+v*(1-Real.exp (-δ*F.card)) ≤ f E S := by
  let j := F.card * N.choose (m+1)
  have hh : c*(ρ*F.card-((∅ : V n).card:ℝ))-p*β*j ≤ -δ*F.card := by
    simp only [j,card_empty,Nat.cast_zero,sub_zero,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hmean (Nat.cast_nonneg (α := ℝ) F.card)]
  have hr : 0 < ρ := by linarith
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Real.exp_le_exp.mpr hh) 1) hv) _)
    (explore hp hf hv hc hβ ht hd hlose hwin j E S ∅ (Subset.refl _) (fun _ h _ => h)
      (empty_subset _) (by simp; positivity) (by simp [TreeAt]) ?_)
  intro L _ hl hl'
  have hn : N+L.card ≤ D.card := by
    exact_mod_cast (show (N:ℝ)+L.card ≤ D.card by linarith)
  have hh : ∀ W ∈ (D \ L).powersetCard (m+1), Disjoint F W := by
    intro W hw
    exact hd.mono (fun y hy => (ht y hy).1) ((mem_powersetCard.mp hw).1.trans sdiff_subset)
  have hsub : optionsAt F (D \ L) m ⊆ S := by
    intro e he
    apply hs e
    · obtain ⟨y,hy,A,hA,rfl⟩ := star_mem.mp he
      exact insert_subset (mem_union_left _ hy)
        ((mem_powersetCard.mp hA).1.trans (sdiff_subset.trans subset_union_right))
    · exact star_size hh (fun _ hw => (mem_powersetCard.mp hw).2) he
  rw [inter_eq_left.mpr hsub,optionsAt,star_card hh,card_powersetCard,card_sdiff_of_subset hl]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))

private structure Growth (m N : ℕ) (p ρ δ : ℝ) : Prop where
  range : p ∈ Set.Icc (0:ℝ) 1
  lo : 1 < ρ
  hi : ρ ≤ 2
  pos : 0 < δ
  rate : ∃ c β : ℝ, 0 < c ∧ β ≤ 1 - Real.exp (-c*((m:ℝ)+1)) ∧
    c*ρ + δ ≤ p*β*(N.choose (m+1))

private def width (m L : ℕ) := 2*L+(m+1)

variable {N L t : ℕ} {ρ δ : ℝ}

private lemma climb {F D : V n} (g : Growth m N p ρ δ) (hf : Bell p f) (hv : 0 ≤ v)
    (ht : TreeAt E m a k U F) (hd : Disjoint U D) (hs : Live m S (F ∪ D))
    (hF : 0 < F.card) (hD : N + width m L*t ≤ D.card) (htime : (L:ℝ) ≤ ρ^t*F.card)
    (hlose : ∀ G R W, E ⊆ G → U ⊆ W → W ⊆ U ∪ D → W.card ≤ U.card + width m L*t →
      Holds S R W → u ≤ f G R)
    (hwin : ∀ G R W Z j, E ⊆ G → U ⊆ W → W ⊆ U ∪ D → W.card ≤ U.card + width m L*t →
      Z ⊆ F ∪ D → L ≤ Z.card → j ≤ k+t → TreeAt G m a j W Z →
      Holds S R (W \ Z) → u+v ≤ f G R) :
    u+v*survival δ F.card ≤ f E S := by
  induction t generalizing E S k U F D with
  | zero =>
    simp at htime
    exact le_trans (add_le_add_right (mul_le_of_le_one_right hv (surv_le _ _)) _)
      (hwin E S U F k (Subset.refl _) (Subset.refl _) subset_union_left (by omega)
        subset_union_left htime (by omega) ht (fun _ he _ => he))
  | succ t ih =>
    by_cases h : L ≤ F.card
    · exact le_trans (add_le_add_right (mul_le_of_le_one_right hv (surv_le _ _)) _)
        (hwin E S U F k (Subset.refl _) (Subset.refl _) subset_union_left (by omega)
          subset_union_left h (by omega) ht (fun _ he _ => he))
    obtain ⟨c,β,hc,hβ,hmean⟩ := g.rate
    have hfu : F ⊆ U := fun y hy => (ht y hy).1
    have hfd := hd.mono_left hfu
    have hl : ρ*(F.card:ℝ) ≤ 2*L := by
      have hh : (F.card:ℝ) ≤ L := by exact_mod_cast (by omega : F.card ≤ L)
      exact (mul_le_mul_of_nonneg_right g.hi (by positivity : 0 ≤ (F.card:ℝ))).trans
        (mul_le_mul_of_nonneg_left hh (by norm_num))
    rw [Nat.mul_succ] at hD
    have hD' : (N:ℝ) + ρ*F.card ≤ D.card := by
      apply le_trans (add_le_add_right hl _)
      exact_mod_cast (show N+2*L ≤ D.card by unfold width at hD; omega)
    have hsur := surv_step g.pos hF (Nat.lt_succ_self _)
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hsur hv) _) ?_
    rw [← mul_assoc]
    refine layer g.range hf (mul_nonneg hv (surv_pos _ _).le) hc hβ g.lo hmean ht hd hs hD' ?_ ?_
    · intro G R hg hr
      exact hlose G R U hg (Subset.refl _) subset_union_left (by omega)
        (fun e he hh => hr e he (hh.mono_right hfu))
    intro G R T hg hr hT ht1 ht2 htree
    have ht3 : T.card ≤ width m L := by
      unfold width
      exact_mod_cast (show (T.card:ℝ) ≤ 2*L+((m:ℝ)+1) by linarith)
    have hft : F.card < T.card := by
      have hp : (0:ℝ) < F.card := by exact_mod_cast hF
      exact_mod_cast (show (F.card:ℝ) < T.card by nlinarith [g.lo])
    have hmon : survival δ (F.card+1) ≤ survival δ T.card := by
      unfold survival
      apply Real.exp_le_exp.mpr
      refine div_le_div_of_nonneg_right (neg_le_neg (Real.exp_le_exp.mpr ?_)) (sq_nonneg _)
      exact mul_le_mul_of_nonpos_left (by exact_mod_cast hft) (neg_nonpos.mpr g.pos.le)
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hmon hv) _) ?_
    have heq : T ∪ (D \ T) = D := union_sdiff_of_subset hT
    have htD : Disjoint (U ∪ T) (D \ T) := disjoint_union_left.mpr
      ⟨hd.mono_right sdiff_subset,disjoint_sdiff⟩
    have hlive : Live m R (T ∪ (D \ T)) := by
      rw [heq]
      exact hr.live hs subset_union_right hfd.symm
    have hct := card_union_le U T
    rw [Nat.mul_succ] at hlose hwin
    refine ih htree htD hlive (by omega) ?_ ?_ ?_ ?_
    · rw [card_sdiff_of_subset hT]; omega
    · rw [pow_succ,mul_assoc] at htime
      exact htime.trans (mul_le_mul_of_nonneg_left ht1.le (pow_nonneg (by linarith [g.lo]) _))
    · intro G' R' W hG hu hw hwc hh
      rw [union_assoc,heq] at hw
      exact hlose G' R' W (hg.trans hG) (subset_union_left.trans hu) hw (by omega)
        (hr.chain hh (hfu.trans (subset_union_left.trans hu)) (Subset.refl _))
    · intro G' R' W Z j hG hu hw hwc hz hzc hj htr hh
      rw [heq] at hz
      rw [union_assoc,heq] at hw
      have hfw : F ⊆ W \ Z := fun x hx => mem_sdiff.mpr
        ⟨hu (mem_union_left _ (hfu hx)),fun h => disjoint_left.mp hfd hx (hz h)⟩
      exact hwin G' R' W Z j (hg.trans hG) (subset_union_left.trans hu) hw (by omega)
        (hz.trans subset_union_right) hzc (by omega) htr (hr.chain hh hfw (Subset.refl _))


private lemma touched (hp : p ∈ Set.Icc (0:ℝ) 1) (hf : Bell p f)
    (I : H n) (hi : I ⊆ S) (hv : 0 ≤ v) {η : ℝ} (hh : η ≤ p*I.card)
    (lose : ∀ R : H n, S \ I ⊆ R → u ≤ f E R)
    (win : ∀ e ∈ I, ∀ R : H n, S \ I ⊆ R → u+v ≤ f (insert e E) R) :
    u+v*(1-Real.exp (-η)) ≤ f E S := by
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hv) _)
    (take_one hp hf I hi lose win)
  have he : 1-p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  apply le_trans (pow_le_pow_left₀ (sub_nonneg.mpr hp.2) he I.card)
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  linarith

private structure Plan (m N L t d J : ℕ) (p ρ δ η : ℝ) : Prop where
  growth : Growth m N p ρ δ
  time : (L:ℝ) ≤ ρ^t
  depth : 1+t+1 ≤ 2^d
  seed : η ≤ p*(J.choose (m+1))
  close : η ≤ p*((L:ℝ)*(L*(N.choose m : ℝ)))
  pos : 0 < η

private def armCost (m L t : ℕ) := m+1+width m L*t
private def armRate (δ η : ℝ) := survival δ 1 * (1-Real.exp (-η))
private def Reserve (m : ℕ) (E : H n) (U : V n) (K : ℕ) (f : H n → H n → ℝ) (u : ℝ) :=
  ∀ (G R : H n) (W : V n), E ⊆ G → W ⊆ U → W.card ≤ K → Live m R (U \ W) → u ≤ f G R

variable {J : ℕ} {η : ℝ}

-- An arm starts with one edge at a common root. Its final frontier remains
-- unqueried, so it can later participate in an independent connecting edge.
private lemma arm {B Z : V n} (g : Plan m N L t d J p ρ δ η) (hf : Bell p f)
    (hv : 0 ≤ v) (ha : a ∉ U ∪ Z) (hz : Disjoint U Z)
    (hs : Live m S (U ∪ Z)) (hB : B ⊆ U) (hb : Live m S (insert a B))
    (hu : N + armCost m L t ≤ U.card) (hj : J ≤ B.card)
    (lose : Reserve m E U (armCost m L t) f u)
    (win : ∀ (G R : H n) (W F B' : V n) (j : ℕ), E ⊆ G → W ⊆ U →
      W.card ≤ armCost m L t → L ≤ F.card → j ≤ 1+t → TreeAt G m a j W F →
      Live m R (U \ W ∪ F ∪ Z) → B' ⊆ U \ W → B.card ≤ B'.card + J + armCost m L t →
      Live m R (insert a B') → u+v ≤ f G R) :
    u+v*armRate δ η ≤ f E S := by
  obtain ⟨A,_,hA,hj'⟩ := exists_subsuperset_card_eq (empty_subset B)
    (show (∅ : V n).card ≤ J by simp) hj
  have hau : a ∉ U := fun h => ha (mem_union_left _ h)
  let I := stars {a} (A.powersetCard (m+1))
  have hh (W) (hw : W ∈ A.powersetCard (m+1)) : Disjoint ({a} : V n) W :=
    disjoint_singleton_left.mpr (fun h => hau (hB (hA ((mem_powersetCard.mp hw).1 h))))
  have hI : I ⊆ S := by
    intro e he
    apply hb
    · obtain ⟨x,hx,W,hw,rfl⟩ := star_mem.mp he
      rw [mem_singleton.mp hx]
      exact insert_subset_insert _ ((mem_powersetCard.mp hw).1.trans hA)
    · exact star_size hh (fun _ hw => (mem_powersetCard.mp hw).2) he
  have hJ : η ≤ p*I.card := by
    simp only [I,star_card hh,card_powersetCard,hj',card_singleton,one_mul]
    exact g.seed
  unfold armRate
  rw [← mul_assoc]
  refine touched g.growth.range hf I hI (mul_nonneg hv (surv_pos _ _).le) hJ ?_ ?_
  · intro R hr
    exact lose E R ∅ (Subset.refl _) (empty_subset _) (by simp)
      ((star_safe hr).live hs (sdiff_subset.trans subset_union_left)
        (disjoint_singleton_right.mpr (by grind)))
  intro e he R hr
  obtain ⟨x,hx,P,hP,rfl⟩ := star_mem.mp he
  have hxa := mem_singleton.mp hx
  subst x
  obtain ⟨hp,hpc⟩ := mem_powersetCard.mp hP
  have hpu := hp.trans (hA.trans hB)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < P.card by omega)
  let G := insert (insert a P) E
  have hG : E ⊆ G := subset_insert _ _
  have ht : TreeAt G m a 1 P {y} := by
    intro z hz
    rw [mem_singleton.mp hz]
    exact ⟨hy,P.erase y,Subset.refl _,.one (by rw [insert_erase hy]; exact mem_insert_self _ _)
      (by rw [card_erase_of_mem hy,hpc]; omega)⟩
  have hR : Live m R (U ∪ Z) := (star_safe hr).live hs (Subset.refl _)
    (disjoint_singleton_right.mpr ha)
  have hBR : Live m R (insert a (B \ A)) := by
    intro e he hc
    apply hr
    refine mem_sdiff.mpr ⟨hb e (he.trans (insert_subset_insert _ sdiff_subset)) hc,?_⟩
    intro hi
    obtain ⟨x,hx,W,hw,rfl⟩ := star_mem.mp hi
    obtain ⟨hw,hwc⟩ := mem_powersetCard.mp hw
    obtain ⟨w,hw'⟩ := card_pos.mp (show 0 < W.card by omega)
    have hwA := hw hw'
    rcases mem_insert.mp (he (mem_insert_of_mem hw')) with he'|he'
    · exact hau (he' ▸ hB (hA hwA))
    · exact (mem_sdiff.mp he').2 hwA
  have heq : P ∪ (U \ P) = U := union_sdiff_of_subset hpu
  rw [← card_singleton y]
  refine climb (L := L) (t := t) g.growth hf hv ht disjoint_sdiff
    (hR.sub (show {y} ∪ (U \ P) ⊆ U ∪ Z by grind)) (by simp)
    (by rw [card_sdiff_of_subset hpu]; unfold armCost at hu; omega)
    (by simpa using g.time) ?_ ?_
  · intro G' R' W hg _ hw hwc hh'
    rw [heq] at hw
    exact lose _ _ W (hG.trans hg) hw (by unfold armCost; omega)
      (hh'.live hR (sdiff_subset.trans subset_union_left) disjoint_sdiff.symm)
  intro G' R' W F j hg _ hw hwc _ hl hj ht' hh'
  rw [heq] at hw
  have hcw : W.card ≤ armCost m L t := by unfold armCost; omega
  have hfw : F ⊆ W := fun x hx => (ht' x hx).1
  refine win G' R' W F ((B \ A) \ W) j (hG.trans hg) hw hcw hl hj ht' ?_ (by grind) ?_ ?_
  · apply hh'.live hR (by grind)
    refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_sdiff.symm.mono_right
      sdiff_subset,disjoint_sdiff⟩,hz.symm.mono_right (sdiff_subset.trans hw)⟩
  · have := (card_le_card_sdiff_add_card : (B \ A).card ≤ ((B \ A) \ W).card + W.card)
    rw [card_sdiff_of_subset hA] at this
    have := card_le_card hA
    omega
  · exact hh'.live hBR (insert_subset_insert _ sdiff_subset)
      ((disjoint_insert_left.mpr ⟨fun h => hau (hw h),disjoint_sdiff.symm⟩).mono_right sdiff_subset)


private lemma Reserve.after {G : H n} {K K' : ℕ} (h : Reserve m E U K f u)
    (hg : E ⊆ G) (hw : W ⊆ U) (hk : W.card + K' ≤ K) :
    Reserve m G (U \ W) K' f u := by
  intro E' R A he ha hc hl
  have hh := card_union_le W A
  refine h E' R (W ∪ A) (hg.trans he) (union_subset hw (ha.trans sdiff_subset)) (by omega) ?_
  exact hl.sub (by grind)

private lemma close_cycle {D A B X Y : V n} {i j : ℕ}
    (g : Plan m N L t d J p ρ δ η) (hf : Bell p f) (hv : 0 ≤ v)
    (ht : TreeAt E m a i A X) (ht' : TreeAt E m a j B Y)
    (hx : L ≤ X.card) (hy : L ≤ Y.card) (hi : i ≤ 1+t) (hj : j ≤ 1+t)
    (hab : Disjoint A B) (hd : Disjoint (A ∪ B) D) (hc : N ≤ D.card)
    (hs : Live m S (D ∪ Y ∪ X))
    (lose : ∀ R, Holds S R X → u ≤ f E R)
    (win : ∀ G R W, E ⊆ G → Holds S R X → W ⊆ D → W.card = m →
      Fork G m {a} (d+1) (A ∪ B ∪ W) → u+v ≤ f G R) :
    u+v*(1-Real.exp (-η)) ≤ f E S := by
  let I := stars Y (D.powersetCard m)
  have hxa : X ⊆ A := fun _ h => (ht _ h).1
  have hyb : Y ⊆ B := fun _ h => (ht' _ h).1
  have hxy := hab.mono hxa hyb
  have hxd := (disjoint_union_left.mp hd).1.mono_left hxa
  have hyd := (disjoint_union_left.mp hd).2.mono_left hyb
  have hiD : ∀ W ∈ D.powersetCard m, Disjoint Y W :=
    fun _ h => hyd.mono_right (mem_powersetCard.mp h).1
  have hXI : ∀ W ∈ I, Disjoint X W := by
    intro W hw
    obtain ⟨y,hy,T,hT,rfl⟩ := star_mem.mp hw
    exact disjoint_insert_right.mpr ⟨disjoint_right.mp hxy hy,
      hxd.mono_right (mem_powersetCard.mp hT).1⟩
  have hI : stars X I ⊆ S := by
    intro e he
    apply hs
    · obtain ⟨x,hx,W,hw,rfl⟩ := star_mem.mp he
      obtain ⟨y,hy,T,hT,rfl⟩ := star_mem.mp hw
      have hh := (mem_powersetCard.mp hT).1
      grind
    · exact star_size hXI (fun _ hw => star_size hiD
        (fun _ h => (mem_powersetCard.mp h).2) hw) he
  have hr : η ≤ p*(stars X I).card := by
    rw [star_card hXI,show I.card=Y.card * D.card.choose m by
      unfold I; rw [star_card hiD,card_powersetCard]]
    push_cast
    have := g.growth.range.1
    refine g.close.trans ?_
    gcongr
  refine touched g.growth.range hf _ hI hv hr (fun R h => lose R (star_safe h)) ?_
  intro e he R hR
  obtain ⟨x,hx,W,hw,rfl⟩ := star_mem.mp he
  obtain ⟨y,hy,T,hT,rfl⟩ := star_mem.mp hw
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hT
  have hdep := g.depth
  exact win _ _ T (subset_insert _ _) (star_safe hR) hs hc
    (bridge (ht.more (subset_insert _ _)) (ht'.more (subset_insert _ _)) hx hy hab
      (hd.mono_right hs) hc.le (mem_insert_self _ _) (by omega) (by omega))

private def cycleCost (m L t : ℕ) := 2*armCost m L t+m
private def cycleRate (δ η : ℝ) := (1-Real.exp (-η))*armRate δ η*armRate δ η

-- Two arms and a connecting edge form a cycle through the root.
private lemma cycle {P : V n} (g : Plan m N L t d J p ρ δ η) (hf : Bell p f)
    (hv : 0 ≤ v) (ha : a ∉ U) (hs : Live m S U) (hP : P ⊆ U)
    (hp : Live m S (insert a P))
    (hu : N + cycleCost m L t ≤ U.card) (hj : 2*J+cycleCost m L t ≤ P.card)
    (lose : Reserve m E U (cycleCost m L t) f u)
    (win : ∀ (G R : H n) (W P' : V n), E ⊆ G → W ⊆ U → W.card ≤ cycleCost m L t →
      Fork G m {a} (d+1) W → Live m R (U \ W) → P' ⊆ U \ W →
      P.card ≤ P'.card + 2*J + cycleCost m L t → Live m R (insert a P') → u+v ≤ f G R) :
    u+v*cycleRate δ η ≤ f E S := by
  have he : 0 ≤ 1-Real.exp (-η) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [g.pos]))
  have hrate := mul_nonneg (surv_pos δ 1).le he
  change 0 ≤ armRate δ η at hrate
  unfold cycleCost at *
  unfold cycleRate
  rw [← mul_assoc,← mul_assoc]
  refine arm (E := E) (Z := ∅) g hf (mul_nonneg (mul_nonneg hv he) hrate)
    (by simpa) (by simp) (by simpa) hP hp (by omega) (by omega) ?_ ?_
  · exact fun G R W hg hw hc => lose G R W hg hw (by omega)
  intro G R A X P' i hg hA hcA hx hi ht hl hp' hj' hb'
  rw [union_empty] at hl
  have hxa : X ⊆ A := fun _ h => (ht _ h).1
  have had : Disjoint (U \ A) X := disjoint_sdiff.symm.mono_right hxa
  have hca := card_sdiff_of_subset hA
  refine arm (E := G) g hf (mul_nonneg hv he) (by grind) had hl hp' hb'
    (by omega) (by omega) (lose.after hg hA (by omega)) ?_
  intro G' R' B Y P'' j hg' hB hcB hy hjb ht' hLive hp'' hj'' hb''
  have hab : Disjoint A B := disjoint_sdiff.mono_right hB
  have hbu := hB.trans sdiff_subset
  have hdu : A ∪ B ⊆ U := union_subset hA hbu
  have hd : Disjoint (A ∪ B) ((U \ A) \ B) := by simp only [disjoint_left]; grind
  have hcb := card_sdiff_of_subset hB
  have hxy : Disjoint X ((U \ A) \ B) := had.symm.mono_right sdiff_subset
  have hcc := card_union_le A B
  have heq : U \ (A ∪ B) = (U \ A) \ B := by ext; simp; grind
  refine close_cycle g hf hv (ht.more hg') ht' hx hy hi hjb hab hd (by omega) hLive ?_ ?_
  · intro R'' hh
    refine lose G' R'' (A ∪ B) (hg.trans hg') hdu (by omega) ?_
    rw [heq]
    exact hh.live hLive (subset_union_left.trans subset_union_left) hxy.symm
  intro G'' R'' W hgg hrr hw hc hfork
  have hw' : W ⊆ U := hw.trans (sdiff_subset.trans sdiff_subset)
  have hc' := card_union_le (A ∪ B) W
  have heq' : U \ (A ∪ B ∪ W) = ((U \ A) \ B) \ W := by rw [← heq]; ext; simp; grind
  have hpx : Disjoint P'' X := hxy.symm.mono_left hp''
  refine win G'' R'' _ (P'' \ W) ((hg.trans hg').trans hgg) (union_subset hdu hw')
    (by omega) hfork ?_ ?_ ?_ ?_
  · rw [heq']
    exact hrr.live hLive (sdiff_subset.trans (subset_union_left.trans subset_union_left))
      (hxy.symm.mono_left sdiff_subset)
  · rw [heq']; exact fun _ hh => mem_sdiff.mpr ⟨hp'' (mem_sdiff.mp hh).1,(mem_sdiff.mp hh).2⟩
  · have := (card_le_card_sdiff_add_card : P''.card ≤ (P'' \ W).card + W.card)
    omega
  · exact hrr.live hb'' (insert_subset_insert _ sdiff_subset)
      (disjoint_insert_left.mpr ⟨fun h => ha (hA (hxa h)),hpx.mono_left sdiff_subset⟩)


private def cost (m L t : ℕ) := 2*cycleCost m L t+1
private def rate (δ η : ℝ) := cycleRate δ η * cycleRate δ η

private lemma cycle_pos (δ : ℝ) (h : 0 < η) : 0 < cycleRate δ η := by
  have hh : 0 < 1-Real.exp (-η) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold cycleRate armRate
  have := surv_pos δ 1
  positivity

private lemma attempt (g : Plan m N L t d J p ρ δ η) (hf : Bell p f) (hv : 0 ≤ v)
    (hs : Live m S U) (hu : N + cost m L t ≤ U.card) (hj : 4*J ≤ N)
    (lose : Reserve m E U (cost m L t) f u)
    (win : ∀ (G R : H n) (W : V n), E ⊆ G → W ⊆ U → W.card ≤ cost m L t →
      Fork G m ∅ (d+2) W → Live m R (U \ W) → u+v ≤ f G R) :
    u+v*rate δ η ≤ f E S := by
  unfold cost at *
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
  let D := U.erase a
  have hD : D ⊆ U := erase_subset _ _
  have hda : a ∉ D := notMem_erase _ _
  have hc : D.card+1=U.card := card_erase_add_one ha
  have hl : Reserve m E D (2*cycleCost m L t) f u := by
    intro G R W hg hw hcw h
    have := card_insert_le a W
    exact lose G R (insert a W) hg (insert_subset ha (hw.trans hD)) (by omega)
      (h.sub (by unfold D; grind))
  unfold rate
  rw [← mul_assoc]
  refine cycle (E := E) g hf (mul_nonneg hv (cycle_pos δ g.pos).le) hda (hs.sub hD)
    (Subset.refl _) (by unfold D; rw [insert_erase ha]; exact hs) (by omega) (by omega) ?_ ?_
  · exact fun G R W hg hw hcw => hl G R W hg hw (by omega)
  intro G R A B hg hA hca hfa hsa hB hcb hsb
  have hcad := card_sdiff_of_subset hA
  refine cycle (E := G) g hf hv (show a ∉ D \ A by grind) hsa hB hsb (by omega)
    (by omega) (hl.after hg hA (by omega)) ?_
  intro G' R' W _ hg' hw hcw hfw hl' _ _ _
  have hd : Disjoint A W := disjoint_sdiff.mono_right hw
  have hwD := hw.trans sdiff_subset
  have hwu := union_subset hA hwD
  have hax : a ∉ A ∪ W := fun h => hda (hwu h)
  have := card_union_le A W
  refine win G' R' (insert a (A ∪ W)) (hg.trans hg') (insert_subset ha (hwu.trans hD))
    (by rw [card_insert_of_notMem hax]; omega) ?_ ?_
  · rw [show d+2=d+1+1 by omega]
    exact .split a (mem_insert_self _ _) A W (by rw [erase_insert hax]; exact subset_union_left)
      (by rw [erase_insert hax]; exact subset_union_right) hd (hfa.more hg') hfw
  · exact hl'.sub (by unfold D; grind)

-- Each attempt seeks two cycles through one root. The affine lower bound
-- charges a fixed cost per required success and credits each remaining attempt.
private lemma trials (hm : 0 < m) (hb : b < 2*m) (g : Plan m N L t d J p ρ δ η)
    (hj : 4*J ≤ N) (T : ℕ) (hT : 0 < T) (j r k : ℕ) (hj' : j ≤ T)
    (hcount : k+r = (m+b)^(d+2)) (hpack : Pack (Fork E m ∅ (d+2)) k X)
    (hd : Disjoint X U) (hs : Live m S U) (hu : N + cost m L t*j ≤ U.card) :
    (rate δ η*j - r)/(rate δ η*T) ≤
      chance p (fun H => makerWins H m b n univ ∅) E S := by
  let q := rate δ η
  have hq : 0 < q := mul_pos (cycle_pos δ g.pos) (cycle_pos δ g.pos)
  have hD : 0 < q*T := by positivity
  change (q*j-r)/(q*T) ≤ _
  induction j generalizing E S X U k r with
  | zero =>
    apply le_trans _ (prob_nn g.growth.range _ _)
    simp only [Nat.cast_zero,mul_zero,zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (by simp) hD.le
  | succ j ih =>
    cases r with
    | zero =>
      apply le_trans (b := (1:ℝ))
      · rw [Nat.cast_zero,sub_zero]
        exact (div_le_one hD).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hj') hq.le)
      rw [← prob_all p S]
      apply prob_mono g.growth.range
      intro G _ _
      apply force_win hm hb (d+2) _ _ _ (by simp)
      rw [← hcount,add_zero]
      exact (hpack.map (P₂ := Fork (E ∪ G) m ∅ (d+2))
        (fun _ h => h.more subset_union_left)).weaken (subset_univ _) le_rfl
    | succ r =>
      have he : (q*(↑(j+1):ℝ) - (↑(r+1):ℝ))/(q*T) =
          (q*j-(↑(r+1):ℝ))/(q*T) + 1/(q*T)*rate δ η := by
        change _ = _ + _ * q
        push_cast
        ring
      rw [he]
      rw [Nat.mul_succ] at hu
      refine attempt g (bell_chance _ _) (by positivity) hs (by omega) hj ?_ ?_
      · intro G R W hg hw hcw hl
        have heq := card_sdiff_of_subset hw
        exact ih (r+1) k (by omega) hcount (hpack.map (fun _ h => h.more hg))
          (hd.mono_right sdiff_subset) hl (by omega)
      intro G R W hg hw hcw hf hl
      rw [show (q*j-(↑(r+1):ℝ))/(q*T) + 1/(q*T) = (q*j-r)/(q*T) by push_cast; ring]
      have heq := card_sdiff_of_subset hw
      have hh : Pack (Fork G m ∅ (d+2)) (k+1) (W ∪ X) :=
        .cons W X subset_union_left subset_union_right (hd.symm.mono_left hw) hf
          (hpack.map (fun _ h => h.more hg))
      exact ih r (k+1) (by omega) (by omega) hh
        (disjoint_union_left.mpr ⟨disjoint_sdiff,hd.mono_right sdiff_subset⟩) hl (by omega)

private lemma finite_upper (hm : 0 < m) (hb : b < 2*m) (g : Plan m N L t d J p ρ δ η)
    (hj : 4*J ≤ N) (T : ℕ) (hT : 0 < T) (hu : N + cost m L t*T ≤ n) :
    1-((m:ℝ)+b)^(d+2)/(rate δ η*T) ≤ winProbability n (m+2) m b p := by
  have h := trials (n := n) (E := ∅) (S := (univ : V n).powersetCard (m+2)) (U := univ)
    hm hb g hj T hT T ((m+b)^(d+2)) 0 le_rfl (zero_add _) (.nil ∅) (by simp)
    (fun _ he hc => mem_powersetCard.mpr ⟨he,hc⟩) (by simpa using hu)
  have hq := mul_pos (cycle_pos δ g.pos) (cycle_pos δ g.pos)
  have hr : 0 < rate δ η := hq
  rw [win_eq]
  simpa only [chance,empty_union,sub_div,div_self (by positivity : rate δ η*(T:ℝ) ≠ 0),
    Nat.cast_pow,Nat.cast_add] using h


private def pool (m n : ℕ) (α : ℝ) : ℕ := ⌈α*n⌉₊ + (m+1)

private lemma pool_rate {α x : ℝ} (hα : 0 < α) (hx : 0 < x) (hn : 0 < n) :
    x*α^(m+1) / ((m+1).factorial : ℝ) ≤
      x/(n:ℝ)^(m+1) * ((pool m n α).choose (m+1) : ℝ) := by
  let N := pool m n α
  have h : α*n ≤ (↑(N+1-(m+1)) : ℝ) := by
    refine le_trans (Nat.le_ceil _) ?_
    exact_mod_cast (show ⌈α*n⌉₊ ≤ N+1-(m+1) by unfold N pool; omega)
  have he := Nat.pow_sub_le_descFactorial N (m+1)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at he
  have he' : (α*n)^(m+1) ≤ ((m+1).factorial : ℝ) * (N.choose (m+1) : ℝ) :=
    (pow_le_pow_left₀ (by positivity) h _).trans (by exact_mod_cast he)
  rw [mul_pow] at he'
  have hf : 0 < ((m+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  change _ ≤ _ * (N.choose (m+1) : ℝ)
  field_simp
  linarith

private lemma choose_rates {x : ℝ} (hx : (m.factorial:ℝ) < x) :
    ∃ α ρ δ : ℝ, 0 < α ∧ α < 1 ∧ 1 < ρ ∧ 0 < δ ∧
      ∀ n : ℕ, 0 < n → x/(n:ℝ)^(m+1) ≤ 1 →
        Growth m (pool m n α) (x/(n:ℝ)^(m+1)) ρ δ := by
  have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx
  have he : ∀ᶠ α : ℝ in 𝓝 1, (m.factorial:ℝ) < x*α^(m+1) :=
    (show Continuous (fun α : ℝ => x*α^(m+1)) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using hx : (m.factorial:ℝ) < x*1^(m+1)))
  obtain ⟨α,hα,hα0,hq⟩ := ((show ∀ᶠ z : ℝ in 𝓝[<] 1, z < 1 from self_mem_nhdsWithin).and
    (((lt_mem_nhds zero_lt_one : ∀ᶠ z : ℝ in 𝓝 1, 0 < z).and he).filter_mono
      nhdsWithin_le_nhds)).exists
  let q := x*α^(m+1)/((m+1).factorial:ℝ)
  let r := (m:ℝ)+1
  have hr : 0 < r := by unfold r; positivity
  have hf : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hqr : 1 < r*q := by
    unfold r q
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    exact hq
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between (lt_min (by norm_num : (1:ℝ)<2) hqr)
  obtain ⟨hρ2,hρq⟩ := lt_min_iff.mp hρ'
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨c,hc,hc'⟩ := exists_between (div_pos (sub_pos.mpr hρq) (mul_pos hρ0 hr))
  rw [lt_div_iff₀ (mul_pos hρ0 hr)] at hc'
  let β := c*r/(1+c*r)
  have hb : 0 < β := by unfold β; positivity
  have hb' : β ≤ 1 - Real.exp (-c*r) := by
    rw [neg_mul,Real.exp_neg,le_sub_comm]
    have h : 0 < 1+c*r := by positivity
    have hh := Real.add_one_le_exp (c*r)
    rw [add_comm] at hh
    rw [← one_div]
    refine le_trans (one_div_le_one_div_of_le h hh) (le_of_eq ?_)
    unfold β
    field_simp
    ring
  have hd : 0 < q*β-c*ρ := by
    apply sub_pos.mpr
    unfold β
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_left hc' hc]
  refine ⟨α,ρ,q*β-c*ρ,hα0,hα,hρ,hd,?_⟩
  intro n hn hp
  refine ⟨⟨by positivity,hp⟩,hρ,hρ2.le,hd,c,β,hc,hb',?_⟩
  have h := mul_le_mul_of_nonneg_right (pool_rate (m := m) hα0 hx0 hn) hb.le
  change q * β ≤ _ at h
  linarith only [h]

private lemma pool_bounds {α : ℝ} (ha : 0 < α) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, 4*pool m n (α/8) ≤ pool m n α ∧
      (pool m n α:ℝ) ≤ α*n+((m:ℝ)+2) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((8*((m:ℝ)+2))/α))] with n hn
  change 8*((m:ℝ)+2)/α ≤ (n:ℝ) at hn
  rw [div_le_iff₀ ha] at hn
  have hl := Nat.le_ceil (α*(n:ℝ))
  have hu := Nat.ceil_lt_add_one (show 0 ≤ α*(n:ℝ) by positivity)
  have hj := Nat.ceil_lt_add_one (show 0 ≤ α/8*(n:ℝ) by positivity)
  constructor
  · have hh : (4:ℝ)*pool m n (α/8) ≤ pool m n α := by
      unfold pool
      push_cast
      linarith
    exact_mod_cast hh
  · unfold pool
    push_cast
    linarith

private lemma closing_bound (hj : J ≤ N) (hn : N ≤ n) (hl : n ≤ L^2)
    (hp : 0 ≤ p) (h : η ≤ p*(J.choose (m+1))) :
    η ≤ p*((L:ℝ)*(L*(N.choose m : ℝ))) := by
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hp)
  have he : J.choose (m+1) ≤ L*(L*N.choose m) := by
    calc
      _ ≤ N.choose (m+1) := Nat.choose_le_choose _ hj
      _ ≤ N.choose (m+1) * (m+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = N.choose m * (N-m) := Nat.choose_succ_right_eq _ _
      _ ≤ N.choose m * L^2 := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  exact_mod_cast he


private lemma linear_small (a b : ℝ) {B ε : ℝ} (hb : 1 < B) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, a+b*(j+1) ≤ ε*B^j := by
  have ht : Tendsto (fun j : ℕ => (a+b*(j+1))/B^j) atTop (𝓝 0) := by
    have h := ((tendsto_pow_const_div_const_pow_of_one_lt 0 hb).const_mul (a+b)).add
      ((tendsto_pow_const_div_const_pow_of_one_lt 1 hb).const_mul b)
    rw [mul_zero,mul_zero,add_zero] at h
    exact h.congr (fun j => by simp; ring)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with j hj
  exact ((div_lt_iff₀ (pow_pos (by linarith : 0 < B) j)).mp hj).le

private lemma cost_le (m h d L : ℕ) (hl : 1 ≤ L) :
    cost m L (h*(d+1)) ≤ (6*m+5+(8+4*(m+1))*h*(d+1))*L := by
  have hh : 2*L+(m+1) ≤ (2+(m+1))*L := by nlinarith
  unfold cost cycleCost armCost width
  nlinarith only [Nat.mul_le_mul_right (h*(d+1)) hh, Nat.mul_le_mul_left (6*m+5) hl]

-- For B greater than m+b take d equal to the integer logarithm to base B^4.
-- Frontiers have size at least the square root of n. The total exploration
-- cost is sublinear even with B^(d+2) attempts.
private lemma scales {B : ℕ} (hB : 1 < B) {α : ℝ} (ha : 0 < α) (ha' : α < 1)
    (m h : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let d := Nat.log (B^4) n
      let L := (B^2)^(d+1)
      1+h*(d+1)+1 ≤ 2^d ∧ n ≤ L^2 ∧
        pool m n α + cost m L (h*(d+1)) * B^(d+2) ≤ n := by
  have hB' : 1 < (B:ℝ) := by exact_mod_cast hB
  have hB0 : 0 < B := by omega
  have h4 : 1 < B^4 := one_lt_pow₀ hB (by decide)
  have ht : Tendsto (Nat.log (B^4)) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    exact (eventually_ge_atTop ((B^4)^k)).mono fun _ hn => Nat.le_log_of_pow_le h4 hn
  let ε := (1-α)/2
  have hε : 0 < ε := by unfold ε; linarith
  have hm := linear_small (6*m+5) ((8+4*((m:ℝ)+1))*h) hB'
    (div_pos hε (by positivity : 0 < (B:ℝ)^4))
  have hd := linear_small 2 h (by norm_num : (1:ℝ)<2) zero_lt_one
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (((m:ℝ)+2)/ε))
  filter_upwards [eventually_gt_atTop 0,ht.eventually hm,ht.eventually hd,hn,
    pool_bounds ha m] with n hn0 hc hd hn hh
  let d := Nat.log (B^4) n
  let L := (B^2)^(d+1)
  let T := B^(d+2)
  change _ ∧ n ≤ L^2 ∧ pool m n α + cost m L (h*(d+1)) * T ≤ n
  have hl : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (by unfold L; positivity)
  have hn' := (div_le_iff₀ hε).mp hn
  refine ⟨?_,?_,?_⟩
  · have hh' : 2+h*(d+1) ≤ 2^d := by
      rw [one_mul] at hd
      exact_mod_cast hd
    change 1+h*(d+1)+1 ≤ 2^d
    omega
  · have hh' : n < (B^4)^(d+1) := Nat.lt_pow_succ_log_self h4 n
    exact hh'.le.trans (by unfold L; rw [← pow_mul,← pow_mul,← pow_mul]; ring_nf; exact le_rfl)
  · have he : B^d * L * T = B^4 * (B^4)^d := by
      unfold L T
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
      congr 1
      ring
    have he' : (B:ℝ)^d * L * T = (B:ℝ)^4 * ((B:ℝ)^4)^d := by exact_mod_cast he
    have hlow : ((B:ℝ)^4)^d ≤ n := by exact_mod_cast Nat.pow_log_le_self (B^4) hn0.ne'
    have hc' : (cost m L (h*(d+1)) : ℝ) * T ≤ ε*n := by
      have hbound : (cost m L (h*(d+1)) : ℝ) ≤
          (6*m+5+(8+4*((m:ℝ)+1))*h*(d+1))*L := by exact_mod_cast cost_le m h d L hl
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg (α := ℝ) T)
        _ ≤ ε/(B:ℝ)^4 * (B:ℝ)^d * L * T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
        _ = ε*((B:ℝ)^4)^d := by
          rw [mul_assoc (ε / _) _ _,mul_assoc (ε / _) _ _,he']
          field_simp
        _ ≤ ε*n := mul_le_mul_of_nonneg_left hlow hε.le
    have hfinal : (pool m n α:ℝ) + (cost m L (h*(d+1)):ℝ)*T ≤ n := by
      unfold ε at *
      linarith only [hh.2,hc',hn']
    exact_mod_cast hfinal


theorem supercritical (hm : 0 < m) (hb : b < 2*m) {x : ℝ} (hx : (m.factorial:ℝ) < x) :
    Tendsto (fun n : ℕ => winProbability n (m+2) m b (x / (n:ℝ)^(m+2-1))) atTop (𝓝 1) := by
  obtain ⟨α,ρ,δ,ha,ha',hr,hd,hg⟩ := choose_rates hx
  have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx
  let η := x*(α/8)^(m+1)/((m+1).factorial:ℝ)
  have he : 0 < η := by unfold η; positivity
  let B := m+b+2
  have hB : 1 < B := by unfold B; omega
  have hB0 : 0 < B := by omega
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt ((B:ℝ)^2) hr
  let j := fun n => Nat.log (B^4) n
  have ht : Tendsto (fun n => j n + 2) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop ((B^4)^k)] with n hn
    exact (Nat.le_log_of_pow_le (one_lt_pow₀ hB (by decide)) hn).trans (Nat.le_add_right _ _)
  have hsmall : ((m:ℝ)+b)/(B:ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    unfold B
    push_cast
    linarith
  have hlim : Tendsto (fun n => 1-((m:ℝ)+b)^(j n+2)/(rate δ η*(↑(B^(j n+2)):ℝ)))
      atTop (𝓝 1) := by
    have hu := tendsto_const_nhds (x := (1:ℝ)) |>.sub
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hsmall).comp ht).div_const (rate δ η))
    rw [zero_div,sub_zero] at hu
    apply hu.congr
    intro n
    simp only [Function.comp_apply,div_pow,Nat.cast_pow]
    ring
  have hp : Tendsto (fun n : ℕ => x/(n:ℝ)^(m+1)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by omega : m+1 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop x
  have hev := hp.eventually (ge_mem_nhds zero_lt_one)
  rw [show m+2-1=m+1 by omega]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0,hev,pool_bounds ha m,scales hB ha ha' m h]
      with n hn hpn hpools hsc
    let d := j n
    let L := (B^2)^(d+1)
    let t := h*(d+1)
    let N := pool m n α
    let J := pool m n (α/8)
    let p := x/(n:ℝ)^(m+1)
    have hsize : N + cost m L t * B^(d+2) ≤ n := hsc.2.2
    have hseed : η ≤ p*(J.choose (m+1)) := pool_rate (by positivity) hx0 hn
    have hj : 4*J ≤ N := hpools.1
    have hplan : Plan m N L t d J p ρ δ η := by
      refine ⟨hg n hn hpn,?_,hsc.1,hseed,closing_bound (by omega) (by omega)
        hsc.2.1 (by unfold p; positivity) hseed,he⟩
      unfold L t
      rw [pow_mul]
      push_cast
      exact pow_le_pow_left₀ (by positivity) hh.le _
    exact finite_upper hm hb hplan hj _ (by positivity) hsize
  · filter_upwards [hev] with n hn
    rw [win_eq,← prob_all (x/(n:ℝ)^(m+1)) ((univ : V n).powersetCard (m+2))]
    exact prob_mono ⟨by positivity,hn⟩ (fun _ _ _ => trivial)


end
end IncidenceGame

theorem OMA.solution : OMA.R_arxiv_2011_13217_R2.H1 := by
  intro m b hm hb hb'
  exact ⟨fun _ hx h => IncidenceGame.subcritical hm hb hx h,
    fun _ h => IncidenceGame.supercritical hm hb' h⟩

import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Reduction Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1 of step Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2
-- Credit: @sturdy4days
-- Source: https://lefttosolve.com/r/176238
-- Source: https://lefttosolve.com/r/178204
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400528
-- Source: https://github.com/lefttosolve2/open-math-agents/commit/dfb33eb27e2e5d092456589328d0e41b4f6b6b87
-- Source: https://arxiv.org/abs/2608.18769
-- Source: https://doi.org/10.2307/2316101

/-!
# Erdős 151 for K₄-free graphs, refining the branch H(n) ≥ 35

We strengthen the explicit order bounds using two triangle-free graphs.
The constructions use three and five pairs of extra vertices on lifts
of 84 and 86 base vertices, respectively. The group graphs are a path
on three vertices and a five-cycle. Every active pair pays one unit
from a tail bound. Each full pair also forbids shifts on two labels.
Changing the coefficient of the tag surplus when two pairs are full
permits a label to be charged twice for different shifts.
This gives R(3,35) ≥ 259 and R(3,36) ≥ 269. Both constructions
extend by appending blocks. These build on @huurou's and @liwenbo92's lifts, the construction of
Coniglio, Furini, Ljubić, San Segundo, Thüerauf and Traversi, and
Grünbaum's 25-vertex graph. The profile and transfer lemmas are from
the imported reduction (receipt 176238). The one-vertex extension and
the deletion estimates of receipt 178204 are used as starting points.

At k = 35 the order n is at least 259. The link hypotheses then bound
all degrees by 34 and the degree plus twice the link edge count by 298.
Averaging over deletions gives independence number i at least 15.
Suppose no induced triangle-free 35-set exists. Starting from a maximum
independent set, mark edges whose endpoints have a common neighbour
already chosen. Two estimates of the number of edges plus four times
the number of marked edges give n ≤ 262 and n + 2i ≤ 292. The proof
uses both the full link budget 1330 − 4n and the uniform bound 298. With
33 neighbours left, all marked neighbours see a single outside point
and are therefore independent. Pricing marked degrees separately at
the first deletion excludes (n,i) = (259,17) and (261,16).

H1 retains the six possible (n,i) pairs. H2 covers every k ≥ 36 with
the original constraints and the two new families of order bounds.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- At most two pairs can be active. Each full pair forbids
-- a cyclic sequence of tags for each of two distinct labels.
-- The shifts are all distinct for any one label.
set_option maxHeartbeats 1800000 in
lemma pair_cost {d : ℕ} (V : Fin d × Fin 2 → Fin 5 × Fin 3)
    (inj : Function.Injective V)
    (row : ∀ g a b, (V (g,a)).1 = (V (g,b)).1 → a = b)
    (J : Finset (Fin d × Fin 2)) (small : (J.image Prod.fst).card ≤ 2) :
    ∃ (e : ℕ) (P : Fin 5 → Finset (Fin 3)),
      e ≤ 2 ∧ J.card ≤ (J.image Prod.fst).card + e ∧
      (∀ j, (P j).card ≤ e) ∧ (∑ j, (P j).card) = 2*e ∧
      ∀ j, ∀ q ∈ P j, ∃ z, V z = (j,q) ∧ ∀ a, (z.1,a) ∈ J := by
  let I := J.image Prod.fst
  let A (a : Fin 2) := I.filter fun g => (g,a) ∈ J
  let C := A 0 ∩ A 1
  have sub (a : Fin 2) : A a ⊆ I := filter_subset _ _
  have ac := card_union_add_card_inter (A 0) (A 1)
  have cnt : J.card = (A 0).card + (A 1).card := by
    have eq (a : Fin 2) : A a = univ.filter (fun g => (g,a) ∈ J) := by
      ext g
      simp only [A,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
      exact fun h => mem_image_of_mem Prod.fst (show (g,a) ∈ J from h)
    have h : (univ.filter fun z => z ∈ J) = J := by ext; simp
    calc
      _ = (univ.filter fun z => z ∈ J).card := congrArg card h.symm
      _ = _ := by
        rw [card_filter,Fintype.sum_prod_type,sum_comm,Fin.sum_univ_two,eq,eq]
        simp only [card_filter]
  have union : (A 0 ∪ A 1).card ≤ I.card :=
    card_le_card (union_subset (sub 0) (sub 1))
  have csub : C ⊆ I := Subset.trans inter_subset_left (sub 0)
  have sz : C.card ≤ 2 := le_trans (card_le_card csub) small
  have extra : J.card ≤ I.card + C.card := by
    change (A 0 ∪ A 1).card + C.card = _ at ac
    omega
  let W := (C ×ˢ (univ : Finset (Fin 2))).image V
  let P (j : Fin 5) := univ.filter fun q : Fin 3 => (j,q) ∈ W
  have sumP : (∑ j, (P j).card) = 2*C.card := by
    have h : (univ.filter fun z => z ∈ W) = W := by ext; simp
    calc
      _ = (univ.filter fun z => z ∈ W).card := by
        rw [card_filter,Fintype.sum_prod_type]
        simp only [P,card_filter]
      _ = 2*C.card := by
        rw [h]
        dsimp only [W]
        rw [card_image_of_injective _ inj,card_product,card_univ,Fintype.card_fin,mul_comm]
  refine ⟨C.card,P,sz,extra,?_,sumP,?_⟩
  · intro j
    let B := (C ×ˢ (univ : Finset (Fin 2))).filter fun z => (V z).1 = j
    have pin : Set.InjOn Prod.fst (B : Set (Fin d × Fin 2)) := by
      rintro ⟨g,a⟩ ha ⟨h,b⟩ hb e
      change g = h at e
      subst h
      exact Prod.ext rfl (row g a b ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
    have left : B.image Prod.fst ⊆ C := by
      intro g hg
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
      exact (mem_product.mp (mem_filter.mp hz).1).1
    have right : P j ⊆ B.image (fun z => (V z).2) := by
      intro q hq
      obtain ⟨z,hz,h⟩ := mem_image.mp (mem_filter.mp hq).2
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,congrArg Prod.fst h⟩,congrArg Prod.snd h⟩
    have le := card_le_card left
    rw [card_image_of_injOn pin] at le
    exact (card_le_card right).trans (card_image_le.trans le)
  · intro j q hq
    obtain ⟨z,hz,h⟩ := mem_image.mp (mem_filter.mp hq).2
    obtain ⟨x,y⟩ := mem_inter.mp (mem_product.mp hz).1
    refine ⟨z,h,?_⟩
    intro a
    fin_cases a
    · exact (mem_filter.mp x).2
    · exact (mem_filter.mp y).2

-- Count tags twice with at most one full pair, once with two.
-- In the latter case a label may be charged two distinct shifts.
set_option maxHeartbeats 1600000 in
lemma count_labels (B : Fin 3 → Finset (Fin 5)) (D F : Finset (Fin 5))
    (P : Fin 5 → Finset (Fin 3)) (e : ℕ) (he : e ≤ 2)
    (small : ∀ j, (P j).card ≤ e) (total : (∑ j, (P j).card) = 2*e)
    (twice : ∀ j ∈ D, 0 < (P j).card → ¬ ∀ i, j ∈ B i)
    (once : ∀ j ∈ F, ∀ i k, j ∈ B i → j ∈ B k → i = k)
    (none : ∀ j ∈ F, 0 < (P j).card → ∀ i, j ∉ B i)
    (missing : ∀ j, 2 ≤ (P j).card → ¬ ∀ i, j ∈ B i)
    (limit : ∀ j ∈ D, 2 ≤ (P j).card → ∀ i k, j ∈ B i → j ∈ B k → i = k) :
    let m := if e = 2 then 1 else 2
    m * (D.card + F.card) + 2*e + (∑ i, (B i).card) ≤ 5*(3+m) := by
  let m : ℕ := if e = 2 then 1 else 2
  let C (j : Fin 5) := univ.filter fun i : Fin 3 => j ∈ B i
  have one (j : Fin 5) :
      m * ((if j ∈ D then 1 else 0) + (if j ∈ F then 1 else 0)) +
        (P j).card + (C j).card ≤ 3+m := by
    have le := card_le_univ (C j)
    rw [Fintype.card_fin] at le
    have few (v : ¬ ∀ i, j ∈ B i) : (C j).card < 3 := by
      by_contra! h
      have eq : C j = univ := eq_of_subset_of_card_le (subset_univ _) (by
        rw [card_univ, Fintype.card_fin]
        exact h)
      apply v
      intro i
      exact (mem_filter.mp (show i ∈ C j by rw [eq]; exact mem_univ _)).2
    have double (u : j ∈ D) (v : 0 < (P j).card) := few (twice j u v)
    have almost (v : 2 ≤ (P j).card) := few (missing j v)
    have oneDouble (u : j ∈ D) (v : 2 ≤ (P j).card) : (C j).card ≤ 1 :=
      card_le_one.mpr fun i a k b => limit j u v i k (mem_filter.mp a).2 (mem_filter.mp b).2
    have single (u : j ∈ F) : (C j).card ≤ 1 :=
      card_le_one.mpr fun i a k b => once j u i k (mem_filter.mp a).2 (mem_filter.mp b).2
    have nil (u : j ∈ F) (v : 0 < (P j).card) : (C j).card = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun i a => none j u v i (mem_filter.mp a).2
    have sz := small j
    dsimp only [m]
    split_ifs <;> grind
  have flip : ∑ j, (C j).card = ∑ i, (B i).card := by
    simp only [C,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← card_filter]
    simp
  have tot (A : Finset (Fin 5)) : (∑ j, if j ∈ A then 1 else 0) = A.card := by
    rw [← card_filter]
    simp
  have h := sum_le_sum (s := univ) (fun j _ => one j)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib,
    tot, tot, total, flip, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact h

-- On a covered label a double
-- cannot coexist with all three copies of that label. Here b = 3
-- denotes the small tail. Otherwise b is the copy of the double.
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 2200000 in
lemma double_gap (q : Fin 3) (b : Fin 4) (a c : Fin 3) (ac : a ≠ c)
    (ha : b.val < 3 → a.val ≠ (b.val+q.val)%3) (hc : b.val < 3 → c.val ≠ (b.val+q.val)%3)
    (hits : ∀ i : Fin 3, ∃ t : Fin 3, t.val ≠ (i.val+q.val)%3 ∧
      (i.val < b.val → a.val ≠ (t.val+1)%3 ∧ c.val ≠ (t.val+1)%3) ∧
      (b.val < i.val → t.val ≠ (a.val+1)%3 ∧ t.val ≠ (c.val+1)%3)) :
    False := by
  obtain ⟨u,hu,p0,_⟩ := hits 0
  obtain ⟨v,hv,p1,q1⟩ := hits 1
  obtain ⟨w,hw,p2,q2⟩ := hits 2
  have key : ∀ (q : Fin 3) (b : Fin 4) (a c u v w : Fin 3), a ≠ c →
      (b.val < 3 → a.val ≠ (b.val+q.val)%3) → (b.val < 3 → c.val ≠ (b.val+q.val)%3) →
      u.val ≠ (0+q.val)%3 → v.val ≠ (1+q.val)%3 → w.val ≠ (2+q.val)%3 →
      (0 < b.val → a.val ≠ (u.val+1)%3 ∧ c.val ≠ (u.val+1)%3) →
      (1 < b.val → a.val ≠ (v.val+1)%3 ∧ c.val ≠ (v.val+1)%3) →
      (2 < b.val → a.val ≠ (w.val+1)%3 ∧ c.val ≠ (w.val+1)%3) →
      (b.val < 1 → v.val ≠ (a.val+1)%3 ∧ v.val ≠ (c.val+1)%3) →
      (b.val < 2 → w.val ≠ (a.val+1)%3 ∧ w.val ≠ (c.val+1)%3) →
      False := by decide +kernel
  exact key q b a c u v w ac ha hc hu hv hw p0 p1 p2 q1 q2

-- Avoiding two shifts leaves at most one tag per large copy.
-- These tags advance with the index of the copy.
lemma shifts_gap (q r i k a b : Fin 3) (qr : q ≠ r) (ik : i ≠ k)
    (aq : a.val ≠ (i.val+q.val)%3) (ar : a.val ≠ (i.val+r.val)%3)
    (bq : b.val ≠ (k.val+q.val)%3) (br : b.val ≠ (k.val+r.val)%3) :
    a ≠ b ∧ (i = 0 → k = 1 → b.val = (a.val+1)%3) := by
  revert q r i k a b
  decide +kernel

lemma equal_shift (q r a b : Fin 3) (i : Fin 4) (hi : i.val < 3) (qr : q ≠ r)
    (aq : a.val ≠ (i.val+q.val)%3) (ar : a.val ≠ (i.val+r.val)%3)
    (bq : b.val ≠ (i.val+q.val)%3) (br : b.val ≠ (i.val+r.val)%3) :
    a = b := by
  revert q r a b i
  decide +kernel

lemma force_equal (a b c d : Fin 3) (cd : c ≠ d)
    (ca : c.val ≠ (a.val+1)%3) (da : d.val ≠ (a.val+1)%3)
    (cb : c.val ≠ (b.val+1)%3) (db : d.val ≠ (b.val+1)%3) :
    a = b := by
  revert a b c d
  decide +kernel

/- Count tags beyond the first tag at each occupied base. The slot
index orders the three large copies before the tail, in slot 3. -/
set_option maxHeartbeats 2600000 in
lemma tag_bound {X : Type} (l : X → Fin 5) (slot : X → Fin 4) (rank : X → ℕ)
    (mono : ∀ x y, (slot x).val < (slot y).val → rank x < rank y)
    (T : X → Finset (Fin 3)) (S D F : Finset X)
    (B : Fin 3 → Finset (Fin 5)) (P : Fin 5 → Finset (Fin 3))
    (e : ℕ) (he : e ≤ 2) (small : ∀ j, (P j).card ≤ e) (total : (∑ j, (P j).card) = 2*e)
    (hb : ∀ i j, j ∈ B i → ∃ x ∈ S, l x = j ∧ (slot x).val = i.val)
    (hs : ∀ x ∈ S, 0 < (T x).card)
    (hd : ∀ x ∈ D, 2 ≤ (T x).card)
    (hf : ∀ x ∈ F, 3 ≤ (T x).card)
    (avoid : ∀ j, ∀ q ∈ P j, ∀ x, l x = j → ∀ a ∈ T x,
      (slot x).val < 3 → a.val ≠ ((slot x).val+q.val)%3)
    (link : ∀ x y, rank x < rank y → l x = l y →
      ∀ a ∈ T x, ∀ b ∈ T y, b.val ≠ (a.val+1)%3)
    (pair : ∀ {x y}, x ≠ y → l x = l y → (T x).card + (T y).card ≤ 3) :
    let m := if e = 2 then 1 else 2
    m * (D.card + F.card) + 2*e + (∑ i, (B i).card) ≤ 5*(3+m) := by
  have uniq (x) (hx : x ∈ F) (y) (hy : y ∈ S) (e : l x = l y) : x = y := by
    by_contra ne
    have := pair ne e
    have := hf x hx
    have := hs y hy
    omega
  have dis (j) (hj : j ∈ F.image l) (hp : 0 < (P j).card) (i) (hi : j ∈ B i) : False := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    obtain ⟨y,hy,e,w⟩ := hb i _ hi
    have eq := uniq x hx y hy e.symm
    subst y
    have full : T x = univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ, Fintype.card_fin]
      exact hf x hx)
    obtain ⟨q,hp'⟩ := card_pos.mp hp
    have hq := avoid _ q hp'
    exact hq x rfl ⟨((slot x).val+q.val)%3, Nat.mod_lt _ (by decide)⟩
      (by rw [full]; exact mem_univ _) (by omega) rfl
  have unique (j) (hj : j ∈ F.image l) (i k) (hi : j ∈ B i) (hk : j ∈ B k) :
      i = k := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    obtain ⟨a,ha,ea,wa⟩ := hb i _ hi
    obtain ⟨b,hb',eb,wb⟩ := hb k _ hk
    have h : a = b := (uniq x hx a ha ea.symm).symm.trans (uniq x hx b hb' eb.symm)
    subst b
    exact Fin.ext (wa.symm.trans wb)
  have gap (j) (hj : j ∈ D.image l) (hp : 0 < (P j).card) (all : ∀ i, j ∈ B i) :
      False := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    obtain ⟨a,c,ha,hc,ac⟩ := one_lt_card_iff.mp (hd x hx)
    obtain ⟨q,hp'⟩ := card_pos.mp hp
    have hq := avoid _ q hp'
    refine double_gap q (slot x) a c ac (hq x rfl a ha) (hq x rfl c hc) ?_
    intro i
    obtain ⟨y,hy,e,w⟩ := hb i _ (all i)
    obtain ⟨t,ht⟩ := card_pos.mp (hs y hy)
    refine ⟨t,?_,?_,?_⟩
    · have h := hq y e t ht (by omega)
      rwa [w] at h
    · intro lt
      have q := link y x (mono y x (by rw [w]; exact lt)) e t ht
      exact ⟨q a ha,q c hc⟩
    · intro lt
      have q := link x y (mono x y (by rw [w]; exact lt)) e.symm
      exact ⟨q a ha t ht,q c hc t ht⟩
  have hit (j) (i) (h : j ∈ B i) :
      ∃ x a, l x = j ∧ (slot x).val = i.val ∧ a ∈ T x ∧
        ∀ q ∈ P j, a.val ≠ (i.val+q.val)%3 := by
    obtain ⟨x,hx,w,s⟩ := hb i _ h
    obtain ⟨a,ha⟩ := card_pos.mp (hs x hx)
    refine ⟨x,a,w,s,ha,?_⟩
    intro q hq
    have g := avoid j q hq x w a ha (by omega)
    rwa [s] at g
  have missing (j) (hp : 2 ≤ (P j).card) (all : ∀ i, j ∈ B i) : False := by
    obtain ⟨q,r,hq,hr,qr⟩ := one_lt_card_iff.mp hp
    obtain ⟨x,a,vx,sx,ha,fa⟩ := hit j 0 (all 0)
    obtain ⟨y,b,vy,sy,hb',fb⟩ := hit j 1 (all 1)
    have g := shifts_gap q r 0 1 a b qr (by decide) (fa _ hq) (fa _ hr) (fb _ hq) (fb _ hr)
    exact link x y (mono x y (by rw [sx,sy]; decide)) (vx.trans vy.symm) a ha b hb'
      (g.2 rfl rfl)
  have limit (j) (hj : j ∈ D.image l) (hp : 2 ≤ (P j).card)
      (i k) (hi : j ∈ B i) (hk : j ∈ B k) : i = k := by
    by_contra ne
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    obtain ⟨q,r,hq,hr,qr⟩ := one_lt_card_iff.mp hp
    obtain ⟨c,d,hc,hd',cd⟩ := one_lt_card_iff.mp (hd z hz)
    have tail : 3 ≤ (slot z).val := by
      by_contra! lt
      exact cd (equal_shift q r c d _ lt qr (avoid _ _ hq z rfl c hc lt)
        (avoid _ _ hr z rfl c hc lt) (avoid _ _ hq z rfl d hd' lt)
        (avoid _ _ hr z rfl d hd' lt))
    obtain ⟨x,a,vx,sx,ha,fa⟩ := hit _ i hi
    obtain ⟨y,b,vy,sy,hb',fb⟩ := hit _ k hk
    have g := shifts_gap q r i k a b qr ne (fa _ hq) (fa _ hr) (fb _ hq) (fb _ hr)
    have va := link x z (mono x z (by omega)) vx a ha
    have vb := link y z (mono y z (by omega)) vy b hb'
    exact g.1 (force_equal a b c d cd (va c hc) (va d hd') (vb c hc) (vb d hd'))
  have di : Set.InjOn l (D : Set X) := by
    intro x hx y hy e
    by_contra ne
    have := pair ne e
    have := hd x hx
    have := hd y hy
    omega
  have fi : Set.InjOn l (F : Set X) := by
    intro x hx y hy e
    by_contra ne
    have := pair ne e
    have := hf x hx
    have := hf y hy
    omega
  have h := count_labels B (D.image l) (F.image l) P e he small total gap unique dis missing limit
  rwa [card_image_of_injOn di,card_image_of_injOn fi] at h

-- Adapt the pointwise count in lift_weight (receipt 176238).
-- The price of an extra tag depends on how many pairs are full.
set_option maxHeartbeats 1800000 in
lemma lift_extend_weight {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {k : ℕ}
    (P : SimpleGraph X) (l : X → Fin 5) (slot : X → Fin 4) (rank : X → ℕ)
    (inj : Function.Injective rank)
    (mono : ∀ x y, (slot x).val < (slot y).val → rank x < rank y)
    (E : SimpleGraph Z)
    (A : Z → X → Fin 3 → Prop)
    (prof : ∀ (S : Finset X) (J : Finset Z),
       (∀ x ∈ S, ∀ y ∈ S, ¬ P.Adj x y) →
       (∀ z ∈ J, ∀ w ∈ J, ¬ E.Adj z w) →
       (∀ z ∈ J, ∀ x ∈ S, ∃ a, ¬ A z x a) →
       ∃ (B : Fin 3 → Finset (Fin 5)) (u e : ℕ) (W : Fin 5 → Finset (Fin 3)),
         (∀ i j, j ∈ B i → ∃ x ∈ S, l x = j ∧ (slot x).val = i.val) ∧
         S.card ≤ 24 + u ∧ S.card ≤ 12 + (∑ i, (B i).card) + u ∧
         u + J.card ≤ k + e ∧ e ≤ 2 ∧
         (∀ j, (W j).card ≤ e) ∧ (∑ j, (W j).card) = 2*e ∧
         ∀ j, ∀ q ∈ W j, ∀ x, l x = j → ∀ a : Fin 3,
           (slot x).val < 3 → a.val = ((slot x).val+q.val)%3 → ∃ z ∈ J, A z x a)
    (R : SimpleGraph (X × Fin 3))
    (adj : ∀ x y, R.Adj x y ↔ P.Adj x.1 y.1 ∨
        l x.1 = l y.1 ∧
          (rank x.1 < rank y.1 ∧ y.2.val = (x.2.val+1)%3 ∨
           rank y.1 < rank x.1 ∧ x.2.val = (y.2.val+1)%3))
    (I : Finset (X × Fin 3)) (hi : R.IsIndepSet (I : Set (X × Fin 3)))
    (J : Finset Z)
    (indJ : ∀ z ∈ J, ∀ w ∈ J, ¬ E.Adj z w)
    (out : ∀ z ∈ J, ∀ x a, (x,a) ∈ I → ¬ A z x a) : I.card + J.card ≤ 30 + k := by
  let T (a : X) := univ.filter fun j : Fin 3 => (a,j) ∈ I
  have inn {a : X} {j : Fin 3} : j ∈ T a ↔ (a,j) ∈ I := by simp [T]
  let succ : Fin 3 → Fin 3 := fun j => ⟨(j.val+1)%3, Nat.mod_lt _ (by decide)⟩
  have si : Function.Injective succ := by
    intro a b h
    have he : (a.val+1)%3 = (b.val+1)%3 := congrArg Fin.val h
    apply Fin.ext
    omega
  have ord {a b : X} (hlt : rank a < rank b) (eq : l a = l b) :
      (T a).card + (T b).card ≤ 3 := by
    have hd : Disjoint ((T a).image succ) (T b) := by
      apply Finset.disjoint_left.mpr
      intro j hj hb
      obtain ⟨i,ha,rfl⟩ := mem_image.mp hj
      have ne : (a,i) ≠ (b,succ i) :=
        fun e => (ne_of_lt hlt) (congrArg rank (congrArg Prod.fst e))
      exact hi (inn.mp ha) (inn.mp hb) ne
        ((adj _ _).mpr (Or.inr ⟨eq, Or.inl ⟨hlt,rfl⟩⟩))
    have bd := card_le_univ ((T a).image succ ∪ T b)
    rw [card_union_of_disjoint hd,card_image_of_injective _ si,Fintype.card_fin] at bd
    exact bd
  have pair {a b : X} (ne : a ≠ b) (eq : l a = l b) :
      (T a).card + (T b).card ≤ 3 := by
    rcases lt_or_gt_of_ne (inj.ne ne) with h | h
    · exact ord h eq
    · rw [Nat.add_comm]
      exact ord h eq.symm
  let S := univ.filter (fun a => 0 < (T a).card)
  let D := univ.filter (fun a => 2 ≤ (T a).card)
  let F := univ.filter (fun a => 3 ≤ (T a).card)
  have count : I.card ≤ S.card + D.card + F.card := by
    have hI : (univ.filter fun z => z ∈ I) = I := by ext; simp
    have e : I.card = ∑ a, (T a).card := by
      calc
        _ = (univ.filter fun z => z ∈ I).card := congrArg card hI.symm
        _ = _ := by rw [card_filter,Fintype.sum_prod_type]; simp only [T,card_filter]
    dsimp only [S,D,F]
    rw [e,card_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro a _
    have lim := card_le_univ (T a)
    rw [Fintype.card_fin] at lim
    split_ifs <;> omega
  have ind : ∀ x ∈ S, ∀ y ∈ S, ¬ P.Adj x y := by
    intro x hx y hy h
    obtain ⟨a,ha⟩ := card_pos.mp (mem_filter.mp hx).2
    obtain ⟨b,hb⟩ := card_pos.mp (mem_filter.mp hy).2
    have ne : (x,a) ≠ (y,b) := fun e => h.ne (congrArg Prod.fst e)
    exact hi (inn.mp ha) (inn.mp hb) ne ((adj _ _).mpr (Or.inl h))
  have out' : ∀ z ∈ J, ∀ x ∈ S, ∃ a, ¬ A z x a := by
    intro z hz x hx
    obtain ⟨a,ha⟩ := card_pos.mp (mem_filter.mp hx).2
    exact ⟨a,out z hz x a (inn.mp ha)⟩
  obtain ⟨B,u,e,W,blocks,size,occ,tail,he,small,total,hits⟩ := prof S J ind indJ out'
  have avoid : ∀ j, ∀ q ∈ W j, ∀ x, l x = j → ∀ a ∈ T x,
      (slot x).val < 3 → a.val ≠ ((slot x).val+q.val)%3 := by
    intro j q hj x w a ha lt eq
    obtain ⟨z,hz,h⟩ := hits j q hj x w a lt eq
    exact out z hz x a (inn.mp ha) h
  have link : ∀ x y, rank x < rank y → l x = l y →
      ∀ a ∈ T x, ∀ b ∈ T y, b.val ≠ (a.val+1)%3 := by
    intro x y h e a ha b hb eq
    exact hi (inn.mp ha) (inn.mp hb)
      (fun xy => (ne_of_lt h) (congrArg rank (congrArg Prod.fst xy)))
      ((adj _ _).mpr (Or.inr ⟨e, Or.inl ⟨h,eq⟩⟩))
  have bill := tag_bound l slot rank mono T S D F B W e he small total blocks
    (fun _ hx => (mem_filter.mp hx).2) (fun _ hx => (mem_filter.mp hx).2)
    (fun _ hx => (mem_filter.mp hx).2) avoid link pair
  dsimp only at bill
  split at bill <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7edee2b01a4cc8ce3a40c2f0c0e27c8e18295c39/reductions/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.lean#L352-L381 (via LTS Wiki)
-- Add a triangle-free graph on the extras. Its adjacent
-- vertices have disjoint neighbourhoods within the lift.
set_option maxHeartbeats 1600000 in
lemma lift_extend {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {k : ℕ}
    (P : SimpleGraph X) (l : X → Fin 5) (slot : X → Fin 4) (rank : X → ℕ)
    (inj : Function.Injective rank)
    (mono : ∀ x y, (slot x).val < (slot y).val → rank x < rank y)
    (E : SimpleGraph Z)
    (A : Z → X → Fin 3 → Prop)
    (free : ∀ z w t, E.Adj z w → E.Adj z t → ¬ E.Adj w t)
    (good : ∀ a b, P.Adj a b → l a ≠ l b ∧
       ∀ c, P.Adj a c → (l b = l c → b = c) ∧ ¬ P.Adj b c)
    (sep : ∀ z x a y b, A z x a → A z y b → ¬ P.Adj x y ∧
       (l x = l y → rank x < rank y → b.val ≠ (a.val+1)%3))
    (cross : ∀ z w, E.Adj z w → ∀ x a, A z x a → ¬ A w x a)
    (prof : ∀ (S : Finset X) (J : Finset Z),
       (∀ x ∈ S, ∀ y ∈ S, ¬ P.Adj x y) →
       (∀ z ∈ J, ∀ w ∈ J, ¬ E.Adj z w) →
       (∀ z ∈ J, ∀ x ∈ S, ∃ a, ¬ A z x a) →
       ∃ (B : Fin 3 → Finset (Fin 5)) (u e : ℕ) (W : Fin 5 → Finset (Fin 3)),
         (∀ i j, j ∈ B i → ∃ x ∈ S, l x = j ∧ (slot x).val = i.val) ∧
         S.card ≤ 24 + u ∧ S.card ≤ 12 + (∑ i, (B i).card) + u ∧
         u + J.card ≤ k + e ∧ e ≤ 2 ∧
         (∀ j, (W j).card ≤ e) ∧ (∑ j, (W j).card) = 2*e ∧
         ∀ j, ∀ q ∈ W j, ∀ x, l x = j → ∀ a : Fin 3,
           (slot x).val < 3 → a.val = ((slot x).val+q.val)%3 → ∃ z ∈ J, A z x a)
    {n : ℕ} (hn : n ≤ Fintype.card X * 3 + Fintype.card Z) : Erdos151.H n ≤ 30 + k := by
  let R : SimpleGraph (X × Fin 3) := {
    Adj x y := P.Adj x.1 y.1 ∨
        l x.1 = l y.1 ∧
          (rank x.1 < rank y.1 ∧ y.2.val = (x.2.val+1)%3 ∨
           rank y.1 < rank x.1 ∧ x.2.val = (y.2.val+1)%3)
    symm := ⟨by
      intro x y h
      rcases h with h | ⟨e,g⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨e.symm,g.symm⟩⟩
    loopless := ⟨by
      intro x h
      rcases h with h | ⟨_,⟨h,_⟩|⟨h,_⟩⟩
      · exact h.ne rfl
      · exact (lt_irrefl _) h
      · exact (lt_irrefl _) h⟩ }
  let W : SimpleGraph ((X × Fin 3) ⊕ Z) := {
    Adj x y := match x,y with
      | .inl a,.inl b => R.Adj a b
      | .inl a,.inr z => A z a.1 a.2
      | .inr z,.inl b => A z b.1 b.2
      | .inr z,.inr w => E.Adj z w
    symm := ⟨by
      rintro (a|a) (b|b) h
      · exact (show R.Adj a b from h).symm
      · exact h
      · exact h
      · exact (show E.Adj a b from h).symm⟩
    loopless := ⟨by
      rintro (a|a) h
      · exact (show R.Adj a a from h).ne rfl
      · exact (show E.Adj a a from h).ne rfl⟩ }
  have no (z) (x y : X × Fin 3) (hx : A z x.1 x.2) (hy : A z y.1 y.2) :
      ¬ R.Adj x y := by
    intro h
    rcases h with h | ⟨e,⟨r,t⟩ | ⟨r,t⟩⟩
    · exact (sep z _ _ _ _ hx hy).1 h
    · exact (sep z _ _ _ _ hx hy).2 e r t
    · exact (sep z _ _ _ _ hy hx).2 e.symm r t
  have tri : W.CliqueFree 3 := by
    have core := lift_triangle P l rank good R (fun _ _ => Iff.rfl)
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c
    · exact core {a,b,c} (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
    · exact no c a b ac bc ab
    · exact no b a c ab bc ac
    · exact cross b c bc _ _ ab ac
    · exact no a b c ab ac bc
    · exact cross a c ac _ _ ab bc
    · exact cross a b ab _ _ ac bc
    · exact free a b c ab ac bc
  apply transfer_bound W tri (30+k)
  · intro I hi
    have left : R.IsIndepSet (I.toLeft : Set (X × Fin 3)) := by
      intro x hx y hy hne h
      exact hi (mem_toLeft.mp hx) (mem_toLeft.mp hy) (fun e => hne (Sum.inl.inj e)) h
    have card := card_toLeft_add_card_toRight (u := I)
    rw [← card]
    apply lift_extend_weight P l slot rank inj mono E A prof R
      (fun _ _ => Iff.rfl) _ left
    · intro z hz w hw h
      have ne : z ≠ w := h.ne
      exact hi (mem_toRight.mp hz) (mem_toRight.mp hw) (fun e => ne (Sum.inr.inj e)) h
    intro z hz x a hx hz'
    exact hi (mem_toLeft.mp hx) (mem_toRight.mp hz) (by simp) hz'
  · simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using hn

-- Attach the extra vertices in pairs. Each vertex sees one
-- label in each of the large blocks. Swap the two choices in
-- the middle block so that each neighbourhood is independent.
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 8000 in
lemma extend_pairs {Y : Type} [Fintype Y] {n d k : ℕ}
    (M : SimpleGraph (Fin d)) (V : Fin d × Fin 2 → Fin 5 × Fin 3)
    (tri : ∀ g h r, M.Adj g h → M.Adj g r → ¬ M.Adj h r)
    (no3 : ∀ g h r, ¬ M.Adj g h → ¬ M.Adj g r → ¬ M.Adj h r →
      g = h ∨ g = r ∨ h = r)
    (table : Function.Injective V)
    (row : ∀ g a b, (V (g,a)).1 = (V (g,b)).1 → a = b)
    (tail : ∃ (U : SimpleGraph Y) (r : Y → Fin 5) (D : Fin d → Y → Prop),
    (∀ a b, U.Adj a b → r a ≠ r b ∧
      ∀ c, U.Adj a c → (r b = r c → b = c) ∧ ¬ U.Adj b c) ∧
    (∀ g a, D g a → ∀ t, r a ≠ (V (g,t)).1) ∧
    (∀ g a b, D g a → D g b → ¬ U.Adj a b ∧ (r a = r b → a = b)) ∧
    (∀ g h, M.Adj g h → ∀ a, D g a → ¬ D h a) ∧
    (∀ (S : Finset Y) (I : Finset (Fin d)), (∀ x ∈ S, ∀ y ∈ S, ¬ U.Adj x y) →
      (∀ g ∈ I, ∀ h ∈ I, ¬ M.Adj g h) →
      (∀ g ∈ I, ∀ x ∈ S, ¬ D g x) → S.card + I.card ≤ k))
    (hn : n ≤ (75 + Fintype.card Y)*3 + d*2) : Erdos151.H n ≤ 30 + k := by
  obtain ⟨P,p,gp,bp⟩ := block25
  obtain ⟨U,r,D,gu,apart,dist,disj,bu⟩ := tail
  let Q : SimpleGraph (Fin 3 × Fin 25) := {
    Adj x y := x.1 = y.1 ∧ P.Adj x.2 y.2
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.2.ne rfl⟩ }
  let lab (x : Fin 3 × Fin 25) := p x.2
  have gq : ∀ a b, Q.Adj a b → lab a ≠ lab b ∧
      ∀ c, Q.Adj a c → (lab b = lab c → b = c) ∧ ¬ Q.Adj b c := by
    intro a b h
    refine ⟨(gp _ _ h.2).1, ?_⟩
    intro c f
    have u := (gp _ _ h.2).2 _ f.2
    exact ⟨fun e => Prod.ext (h.1.symm.trans f.1) (u.1 e),fun t => u.2 t.2⟩
  let X := (Fin 3 × Fin 25) ⊕ Y
  let l : X → Fin 5 := Sum.elim lab r
  let slot : X → Fin 4 := Sum.elim
    (fun x => ⟨x.1.val, by omega⟩) (fun _ => 3)
  let rank : X → ℕ := Sum.elim (fun x => 25*x.1.val+x.2.val) (fun x => 75+(Fintype.equivFin Y x).val)
  have inj : Function.Injective rank := by
    rintro (⟨i,x⟩|x) (⟨j,y⟩|y) e <;> dsimp [rank] at e
    · have ij : i = j := by omega
      have xy : x = y := by omega
      rw [ij,xy]
    · omega
    · omega
    · apply congrArg Sum.inr
      apply (Fintype.equivFin Y).injective
      exact Fin.ext (by omega)
  have mono : ∀ x y, (slot x).val < (slot y).val → rank x < rank y := by
    rintro (⟨i,x⟩|x) (⟨j,y⟩|y) e <;> dsimp [slot,rank] at e ⊢ <;> omega
  let E : SimpleGraph (Fin d × Fin 2) := {
    Adj z w := M.Adj z.1 w.1
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => h.ne rfl⟩ }
  let choose (a : Fin 2) (i : Fin 3) := if i = 1 then 1-a else a
  have inv : ∀ a i, choose (choose a i) i = a := by
    dsimp only [choose]
    decide +kernel
  let key (z : Fin d × Fin 2) (i : Fin 3) := (z.1, choose z.2 i)
  let attach (z : Fin d × Fin 2) (i : Fin 3) : Fin 5 × Fin 3 :=
    ((V (key z i)).1,⟨(i.val + (V (key z i)).2.val)%3, Nat.mod_lt _ (by decide)⟩)
  have skip : ∀ z i j, (attach z i).1 = (attach z j).1 → i.val ≤ j.val →
      (attach z j).2.val ≠ ((attach z i).2.val+1)%3 := by
    intro z i j h le
    have same := row z.1 (choose z.2 i) (choose z.2 j) h
    have eq : key z i = key z j := Prod.ext rfl same
    have calc3 : ∀ (a : Fin 2) (i j q : Fin 3), choose a i = choose a j → i.val ≤ j.val →
        (j.val+q.val)%3 ≠ ((i.val+q.val)%3+1)%3 := by
      dsimp only [choose]
      decide +kernel
    dsimp only [attach]
    rw [eq]
    exact calc3 _ _ _ _ same le
  have side : ∀ z w, E.Adj z w → ∀ i, attach z i ≠ attach w i := by
    intro z w h i v
    have e := congrArg Prod.fst v
    change (V (key z i)).1 = (V (key w i)).1 at e
    have f : ((attach z i).2).val = ((attach w i).2).val :=
      congrArg Fin.val (congrArg Prod.snd v)
    have cancel : ∀ i a b : Fin 3, (i.val+a.val)%3 = (i.val+b.val)%3 → a = b :=
      by decide +kernel
    have g := table (Prod.ext e (cancel i _ _ f))
    have r := congrArg Prod.fst g
    exact (show M.Adj z.1 w.1 from h).ne r
  let A (z : Fin d × Fin 2) : X → Fin 3 → Prop :=
    Sum.elim (fun x a => (lab x,a) = attach z x.1) (fun x _ => D z.1 x)
  apply lift_extend (k := k) (Q ⊕g U) l slot rank inj mono E A
    (fun z w t => tri z.1 w.1 t.1) (labels_sum Q U lab r gq gu)
  · rintro z (x|x) a (y|y) b hx hy
    · change (lab x,a) = attach z x.1 at hx
      change (lab y,b) = attach z y.1 at hy
      have ex : lab x = (attach z x.1).1 := congrArg Prod.fst hx
      have ey : lab y = (attach z y.1).1 := congrArg Prod.fst hy
      refine ⟨?_,?_⟩
      · intro h
        have g : Q.Adj x y := sum_adj_inl.mp h
        rw [g.1] at ex
        exact (gp _ _ g.2).1 (ex.trans ey.symm)
      · intro e t
        change lab x = lab y at e
        dsimp [rank] at t
        have ea : a = (attach z x.1).2 := congrArg Prod.snd hx
        have eb : b = (attach z y.1).2 := congrArg Prod.snd hy
        rw [ea,eb]
        exact skip z _ _ (ex.symm.trans (e.trans ey)) (by omega)
    · refine ⟨by simp, ?_⟩
      change (lab x,a) = attach z x.1 at hx
      intro e
      change lab x = r y at e
      exact (apart z.1 y hy (choose z.2 x.1) (e.symm.trans (congrArg Prod.fst hx))).elim
    · refine ⟨by simp, ?_⟩
      intro _ t
      dsimp [rank] at t
      omega
    · have h := dist z.1 x y hx hy
      refine ⟨fun d => h.1 (sum_adj_inr.mp d), ?_⟩
      intro eq lt
      have e := h.2 eq
      subst y
      exact (lt_irrefl _ lt).elim
  · rintro z w h (x|x) a p q
    · change (lab x,a) = attach z x.1 at p
      change (lab x,a) = attach w x.1 at q
      exact side z w h _ (p.symm.trans q)
    · exact disj z.1 w.1 h x p q
  · intro S J hs hj ha
    let C (i : Fin 3) := univ.filter fun x : Fin 25 => (i,x) ∈ S.toLeft
    have each (i : Fin 3) :
        (C i).card ≤ 8 ∧ (C i).card + 5 ≤ 8 + 1 + ((C i).image p).card := by
      apply bp
      intro x hx y hy e
      exact hs _ (mem_toLeft.mp (mem_filter.mp hx).2) _
        (mem_toLeft.mp (mem_filter.mp hy).2) (sum_adj_inl.mpr ⟨rfl,e⟩)
    let I := J.image Prod.fst
    have iok : ∀ g ∈ I, ∀ h ∈ I, ¬ M.Adj g h := by
      intro g hg h hh
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hh
      exact hj z hz w hw
    have two : I.card ≤ 2 := by
      by_contra! too
      obtain ⟨g,h,r,hg,hh,hr,gh,gr,hhr⟩ := two_lt_card_iff.mp too
      exact (no3 g h r (iok _ hg _ hh) (iok _ hg _ hr) (iok _ hh _ hr)).elim gh
        (fun t => t.elim gr hhr)
    obtain ⟨e,W,he,bill,bounds,total,forbid⟩ := pair_cost V table row J two
    have small := bu S.toRight I (fun x hx y hy f =>
      hs _ (mem_toRight.mp hx) _ (mem_toRight.mp hy) (sum_adj_inr.mpr f)) iok (by
        intro g hg a h
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
        obtain ⟨b,hb⟩ := ha z hz _ (mem_toRight.mp h)
        exact hb)
    have card : S.toLeft.card = ∑ i, (C i).card := by
      have h : (univ.filter fun x => x ∈ S.toLeft) = S.toLeft := by ext; simp
      calc
        _ = (univ.filter fun x => x ∈ S.toLeft).card := congrArg Finset.card h.symm
        _ = _ := by rw [card_filter,Fintype.sum_prod_type]; simp only [C,card_filter]
    have tot := card_toLeft_add_card_toRight (u := S)
    have l1 := sum_le_sum (s := univ) (fun i _ => (each i).1)
    have l2 := sum_le_sum (s := univ) (fun i _ => (each i).2)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at l1 l2
    change J.card ≤ I.card + e at bill
    refine ⟨fun i => (C i).image p, S.toRight.card, e, W, ?_, by omega, ?_,
      by omega, he, bounds, total, ?_⟩
    · intro i j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact ⟨Sum.inl (i,x),mem_toLeft.mp (mem_filter.mp hx).2,rfl,rfl⟩
    · dsimp only
      omega
    rintro j q hq (x|x) w a lt v
    · obtain ⟨z,hz,hz'⟩ := forbid j q hq
      let y := (z.1,choose z.2 x.1)
      have eq : key y x.1 = z := Prod.ext rfl (inv z.2 x.1)
      refine ⟨y,hz' _,?_⟩
      change lab x = j at w
      change a.val = (x.1.val+q.val)%3 at v
      change (lab x,a) = attach y x.1
      dsimp only [attach]
      rw [eq,hz]
      exact Prod.ext w (Fin.ext v)
    · change (3 : ℕ) < 3 at lt
      omega
  · simpa only [X,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using hn

-- The attachments are unchanged when appending ordinary blocks.
lemma tail_sum {X Y : Type} {k t d : ℕ}
    (M : SimpleGraph (Fin d)) (V : Fin d × Fin 2 → Fin 5 × Fin 3)
    (tail : ∃ (U : SimpleGraph X) (r : X → Fin 5) (D : Fin d → X → Prop),
    (∀ a b, U.Adj a b → r a ≠ r b ∧
      ∀ c, U.Adj a c → (r b = r c → b = c) ∧ ¬ U.Adj b c) ∧
    (∀ g a, D g a → ∀ t, r a ≠ (V (g,t)).1) ∧
    (∀ g a b, D g a → D g b → ¬ U.Adj a b ∧ (r a = r b → a = b)) ∧
    (∀ g h, M.Adj g h → ∀ a, D g a → ¬ D h a) ∧
    (∀ (S : Finset X) (I : Finset (Fin d)), (∀ x ∈ S, ∀ y ∈ S, ¬ U.Adj x y) →
      (∀ g ∈ I, ∀ h ∈ I, ¬ M.Adj g h) →
      (∀ g ∈ I, ∀ x ∈ S, ¬ D g x) → S.card + I.card ≤ k))
    (right : ∃ (G : SimpleGraph (Y)) (l : (Y) → Fin 5),
    (∀ a b, G.Adj a b → l a ≠ l b ∧
       ∀ c, G.Adj a c → (l b = l c → b = c) ∧ ¬ G.Adj b c) ∧
    (∀ S : Finset (Y), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → S.card ≤ t)) :
    ∃ (U : SimpleGraph (X ⊕ Y)) (r : (X ⊕ Y) → Fin 5) (D : Fin d → (X ⊕ Y) → Prop),
    (∀ a b, U.Adj a b → r a ≠ r b ∧
      ∀ c, U.Adj a c → (r b = r c → b = c) ∧ ¬ U.Adj b c) ∧
    (∀ g a, D g a → ∀ t, r a ≠ (V (g,t)).1) ∧
    (∀ g a b, D g a → D g b → ¬ U.Adj a b ∧ (r a = r b → a = b)) ∧
    (∀ g h, M.Adj g h → ∀ a, D g a → ¬ D h a) ∧
    (∀ (S : Finset (X ⊕ Y)) (I : Finset (Fin d)), (∀ x ∈ S, ∀ y ∈ S, ¬ U.Adj x y) →
      (∀ g ∈ I, ∀ h ∈ I, ¬ M.Adj g h) →
      (∀ g ∈ I, ∀ x ∈ S, ¬ D g x) → S.card + I.card ≤ k+t) := by
  obtain ⟨U,r,D,gu,apart,dist,disj,bu⟩ := tail
  obtain ⟨Q,p,hq,bq⟩ := right
  let A (z : Fin d) : X ⊕ Y → Prop := Sum.elim (D z) (fun _ => False)
  refine ⟨U ⊕g Q,Sum.elim r p,A,labels_sum U Q r p gu hq,?_,?_,?_,?_⟩
  · rintro z (x|x) hx
    · exact apart z x hx
    · exact False.elim hx
  · rintro z (x|x) (y|y) hx hy
    · have d := dist z x y hx hy
      exact ⟨fun e => d.1 (sum_adj_inl.mp e),fun f => congrArg Sum.inl (d.2 f)⟩
    · exact False.elim hy
    · exact False.elim hx
    · exact False.elim hx
  · rintro z w h (x|x) hx
    · exact disj z w h x hx
    · exact False.elim hx
  intro S J hs hj ha
  have a := bu S.toLeft J (fun _ hx _ hy e =>
    hs _ (mem_toLeft.mp hx) _ (mem_toLeft.mp hy) (sum_adj_inl.mpr e))
    hj (fun z hz x hx => ha z hz _ (mem_toLeft.mp hx))
  have b := bq S.toRight fun _ hx _ hy e =>
    hs _ (mem_toRight.mp hx) _ (mem_toRight.mp hy) (sum_adj_inr.mpr e)
  have sz := card_toLeft_add_card_toRight (u := S)
  omega

lemma grow_pairs {X : Type} [Fintype X] {k n d : ℕ}
    (M : SimpleGraph (Fin d)) (V : Fin d × Fin 2 → Fin 5 × Fin 3)
    (tri : ∀ g h r, M.Adj g h → M.Adj g r → ¬ M.Adj h r)
    (no3 : ∀ g h r, ¬ M.Adj g h → ¬ M.Adj g r → ¬ M.Adj h r →
      g = h ∨ g = r ∨ h = r)
    (table : Function.Injective V)
    (row : ∀ g a b, (V (g,a)).1 = (V (g,b)).1 → a = b)
    (b : ∃ (U : SimpleGraph X) (r : X → Fin 5) (D : Fin d → X → Prop),
    (∀ a b, U.Adj a b → r a ≠ r b ∧
      ∀ c, U.Adj a c → (r b = r c → b = c) ∧ ¬ U.Adj b c) ∧
    (∀ g a, D g a → ∀ t, r a ≠ (V (g,t)).1) ∧
    (∀ g a b, D g a → D g b → ¬ U.Adj a b ∧ (r a = r b → a = b)) ∧
    (∀ g h, M.Adj g h → ∀ a, D g a → ¬ D h a) ∧
    (∀ (S : Finset X) (I : Finset (Fin d)), (∀ x ∈ S, ∀ y ∈ S, ¬ U.Adj x y) →
      (∀ g ∈ I, ∀ h ∈ I, ¬ M.Adj g h) →
      (∀ g ∈ I, ∀ x ∈ S, ¬ D g x) → S.card + I.card ≤ k))
    (q s u v : ℕ)
    (hn : n ≤ (75 + Fintype.card X)*3 + d*2 + 75*q + 60*s + 15*u + 6*v) :
    Erdos151.H n ≤ 30 + k + 8*q + 7*s + 2*u + v := by
  induction v generalizing X k with
  | succ v ih =>
    have c := ih (tail_sum M V b short2) (by
      simp only [Fintype.card_sum,Fintype.card_fin]
      omega)
    omega
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at hn ⊢
    induction u generalizing X k with
    | succ u ih =>
      have c := ih (tail_sum M V b short5) (by
        simp only [Fintype.card_sum,Fintype.card_fin]
        omega)
      omega
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero] at hn ⊢
      induction s generalizing X k with
      | succ s ih =>
        have c := ih (tail_sum M V b (ordinary_block block20)) (by
          simp only [Fintype.card_sum,Fintype.card_fin]
          omega)
        omega
      | zero =>
        simp only [Nat.mul_zero,Nat.add_zero] at hn ⊢
        induction q generalizing X k with
        | succ q ih =>
          have c := ih (tail_sum M V b (ordinary_block block25)) (by
            simp only [Fintype.card_sum,Fintype.card_fin]
            omega)
          omega
        | zero =>
          simp only [Nat.mul_zero,Nat.add_zero] at hn ⊢
          exact extend_pairs M V tri no3 table row b hn

-- Test the tail and the active pairs together by adding one
-- auxiliary vertex for each pair. The large blocks play no part
-- in this finite independence calculation.
lemma tail_bound {d p k : ℕ} (U : SimpleGraph (Fin p)) (M : SimpleGraph (Fin d))
    (D : Fin d → Fin p → Prop) (R : ℕ → ℕ → Bool)
    (a0 : ∀ x y, ¬ U.Adj x y → R x.val y.val = false)
    (a1 : ∀ g x, ¬ D g x → R x.val (p+g.val) = false ∧ R (p+g.val) x.val = false)
    (a2 : ∀ g h, ¬ M.Adj g h → R (p+g.val) (p+h.val) = false)
    (test : ∀ T : Finset ℕ, (∀ x ∈ T, x < p+d) →
      (∀ x ∈ T, ∀ y ∈ T, R x y = false) → T.card < k+1)
    (S : Finset (Fin p)) (I : Finset (Fin d))
    (hs : ∀ x ∈ S, ∀ y ∈ S, ¬ U.Adj x y)
    (hj : ∀ g ∈ I, ∀ h ∈ I, ¬ M.Adj g h)
    (ha : ∀ g ∈ I, ∀ x ∈ S, ¬ D g x) :
    S.card + I.card ≤ k := by
  let f (g : Fin d) := p+g.val
  let T := S.image Fin.val ∪ I.image f
  have e : T.card < k+1 := by
    apply test
    · intro x hx
      rcases mem_union.mp hx with h|h
      · obtain ⟨i,_,rfl⟩ := mem_image.mp h
        omega
      · obtain ⟨g,_,rfl⟩ := mem_image.mp h
        dsimp [f]
        omega
    · intro x hx y hy
      rcases mem_union.mp hx with h|h
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        rcases mem_union.mp hy with v|v
        · obtain ⟨j,hj',rfl⟩ := mem_image.mp v
          exact a0 i j (hs i hi j hj')
        · obtain ⟨g,hg,rfl⟩ := mem_image.mp v
          exact (a1 g i (ha g hg i hi)).1
      · obtain ⟨g,hg,rfl⟩ := mem_image.mp h
        rcases mem_union.mp hy with v|v
        · obtain ⟨j,hj',rfl⟩ := mem_image.mp v
          exact (a1 g j (ha g hg j hj')).2
        · obtain ⟨w,hw,rfl⟩ := mem_image.mp v
          exact a2 g w (hj g hg w hw)
  have inj : Function.Injective f := by
    intro g h v
    dsimp [f] at v
    omega
  have sep : Disjoint (S.image Fin.val) (I.image f) := by
    apply Finset.disjoint_left.mpr
    intro a ha' hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha'
    obtain ⟨g,_,v⟩ := mem_image.mp hb
    dsimp [f] at v
    omega
  dsimp only [T] at e
  rw [card_union_of_disjoint sep,card_image_of_injective _ Fin.val_injective,
    card_image_of_injective _ inj] at e
  exact Nat.le_of_lt_succ e

-- Tail on 9 vertices, 3 pairs. All matrices use row-major
-- order. The first bit of each row is its least significant one.
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 16000 in
theorem grow258 {n : ℕ} (q s u v : ℕ)
    (hn : n ≤ 258 + 75*q + 60*s + 15*u + 6*v) :
    Erdos151.H n ≤ 34 + 8*q + 7*s + 2*u + v := by
  let M : SimpleGraph (Fin 3) := {
    Adj x y := Nat.testBit 228 (3*x.val+y.val) = true
    symm := ⟨by decide +kernel⟩
    loopless := ⟨by decide +kernel⟩ }
  let V (z : Fin 3 × Fin 2) : Fin 5 × Fin 3 :=
    ![![(1,0),(3,2)], ![(0,0),(2,2)], ![(0,1),(3,0)]] z.1 z.2
  let U : SimpleGraph (Fin 9) := {
    Adj x y := Nat.testBit 611915723321087755587860 (9*x.val+y.val) = true
    symm := ⟨by decide +kernel⟩
    loopless := ⟨by decide +kernel⟩ }
  let r (x : Fin 9) : Fin 5 := ⟨x.val/2,Nat.div_lt_of_lt_mul (Nat.lt_succ_of_lt x.isLt)⟩
  let D (g : Fin 3) (x : Fin 9) := Nat.testBit 6457634 (9*g.val+x.val) = true
  let R (a b : ℕ) := Nat.testBit 8496601566008924942878426019345169396302100 (12*a+b)
  refine grow_pairs (X := Fin 9) (k := 4) M V ?_ ?_ ?_ ?_ ⟨U,r,D,?_,?_,?_,?_,?_⟩
    q s u v (by rw [Fintype.card_fin]; exact hn)
  · dsimp [M]
    decide +kernel
  · dsimp [M]
    decide +kernel
  · have key : ∀ (g : Fin 3) (a : Fin 2) (h : Fin 3) (b : Fin 2),
        V (g,a) = V (h,b) → (g,a) = (h,b) := by
      dsimp only [V]
      decide +kernel
    exact fun ⟨g,a⟩ ⟨h,b⟩ => key g a h b
  · dsimp only [V]
    decide +kernel
  · dsimp [U,r]
    decide +kernel
  · dsimp [D,r,V]
    decide +kernel
  · dsimp [D,r,U]
    decide +kernel
  · dsimp [D,M]
    decide +kernel
  apply tail_bound U M D R
  · dsimp [U,R]
    decide +kernel
  · dsimp [D,R]
    decide +kernel
  · dsimp [M,R]
    decide +kernel
  apply enum_bound R 12 5
  dsimp [R]
  decide +kernel

/-- A triangle-free witness for R(3,35) ≥ 259. -/
theorem witness258 : Erdos151.H 258 ≤ 34 :=
  grow258 0 0 0 0 (by decide)

theorem order_cut258 {k n : ℕ} (hk : k ≤ Erdos151.H n)
    (q s u v : ℕ) (lt : 34 + 8*q + 7*s + 2*u + v < k) :
    258 + 75*q + 60*s + 15*u + 6*v < n := by
  by_contra! h
  have g := grow258 q s u v h
  omega

-- Tail on 11 vertices, 5 pairs. All matrices use row-major
-- order. The first bit of each row is its least significant one.
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 16000 in
theorem grow268 {n : ℕ} (q s u v : ℕ)
    (hn : n ≤ 268 + 75*q + 60*s + 15*u + 6*v) :
    Erdos151.H n ≤ 35 + 8*q + 7*s + 2*u + v := by
  let M : SimpleGraph (Fin 5) := {
    Adj x y := Nat.testBit 5360024 (5*x.val+y.val) = true
    symm := ⟨by decide +kernel⟩
    loopless := ⟨by decide +kernel⟩ }
  let V (z : Fin 5 × Fin 2) : Fin 5 × Fin 3 :=
    ![![(2,0),(4,0)], ![(3,0),(4,1)], ![(0,0),(3,1)],
      ![(0,1),(1,0)], ![(0,2),(1,1)]] z.1 z.2
  let U : SimpleGraph (Fin 11) := {
    Adj x y := Nat.testBit 337510410038313559524980674961506856 (11*x.val+y.val) = true
    symm := ⟨by decide +kernel⟩
    loopless := ⟨by decide +kernel⟩ }
  let r (x : Fin 11) : Fin 5 := ![0,0,0,1,1,2,2,3,3,4,4] x
  let D (g : Fin 5) (x : Fin 11) := Nat.testBit 12391775419392010 (11*g.val+x.val) = true
  let R (a b : ℕ) := Nat.testBit 19336561502410414766457437337096584071963675411513665221853080365071028191784 (16*a+b)
  refine grow_pairs (X := Fin 11) (k := 5) M V ?_ ?_ ?_ ?_ ⟨U,r,D,?_,?_,?_,?_,?_⟩
    q s u v (by rw [Fintype.card_fin]; exact hn)
  · dsimp [M]
    decide +kernel
  · dsimp [M]
    decide +kernel
  · have key : ∀ (g : Fin 5) (a : Fin 2) (h : Fin 5) (b : Fin 2),
        V (g,a) = V (h,b) → (g,a) = (h,b) := by
      dsimp only [V]
      decide +kernel
    exact fun ⟨g,a⟩ ⟨h,b⟩ => key g a h b
  · dsimp only [V]
    decide +kernel
  · dsimp [U,r]
    decide +kernel
  · dsimp [D,r,V]
    decide +kernel
  · dsimp [D,r,U]
    decide +kernel
  · dsimp [D,M]
    decide +kernel
  apply tail_bound U M D R
  · dsimp [U,R]
    decide +kernel
  · dsimp [D,R]
    decide +kernel
  · dsimp [M,R]
    decide +kernel
  apply enum_bound R 16 6
  dsimp [R]
  decide +kernel

/-- A triangle-free witness for R(3,36) ≥ 269. -/
theorem witness268 : Erdos151.H 268 ≤ 35 :=
  grow268 0 0 0 0 (by decide)

theorem order_cut268 {k n : ℕ} (hk : k ≤ Erdos151.H n)
    (q s u v : ℕ) (lt : 35 + 8*q + 7*s + 2*u + v < k) :
    268 + 75*q + 60*s + 15*u + 6*v < n := by
  by_contra! h
  have g := grow268 q s u v h
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404567
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396664
-- Source: https://lefttosolve.com/r/175742
-- Source: https://lefttosolve.com/r/175772
/-
Adapt the ordinary independence estimate of Alpha34 in receipt 178204.
The link estimates use @Brian-Otten and @liwenbo92. The ordered-edge
accounting follows the parent, which credits @jasperg619. Here the
maximum degree is 34, the link budget is 298, and the last four rows
change. The three estimates share local notation for induced subgraphs.
-/
namespace Alpha35
open SimpleGraph Finset
open scoped Classical

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem bounds {n : ℕ} :
    (∀ (G : SimpleGraph (Fin n)) (A : Finset (Fin n)),
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)) →
      (∀ J ⊆ A, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → J.card ≤ 3) → A.card ≤ 8) ∧
    (∀ (G : SimpleGraph (Fin n)), G.CliqueFree 4 → ∀ A : Finset (Fin n),
      (∀ J ⊆ A, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → J.card ≤ 2) → A.card ≤ 8) ∧
    (∀ (G : SimpleGraph (Fin n)), G.CliqueFree 4 → 258 ≤ n →
      (∀ v, (univ.filter (G.Adj v)).card ≤ 34) →
      (∀ v, (univ.filter (G.Adj v)).card +
        (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤ 298) →
      15 ≤ G.indepNum) := by
  let nb (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :=
    S.filter (G.Adj v)

  let deg (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :=
    (nb G S v).card

  let cnt (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
    ∑ v ∈ S, deg G S v

  let rest (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :=
    S \ insert v (nb G S v)

  let Cap (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (j : ℕ) : Prop :=
    ∀ J ⊆ S, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → J.card ≤ j

  let NoTri (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bef1012e776036bc39043545138ad421ee628c4c/reductions/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.lean#L885-L941 (via LTS Wiki)
  -- Adapted from the parent's ordered-edge accounting in marked_budget.
  have cost_join (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)}
      (h : Disjoint A B) (x : Fin n) : deg G (A ∪ B) x = deg G A x + deg G B x := by
    unfold deg nb
    rw [filter_union, card_union_of_disjoint]
    exact h.mono (filter_subset _ _) (filter_subset _ _)

  have cut_symm (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
      (∑ x ∈ A, deg G B x) = ∑ y ∈ B, deg G A y := by
    simp only [deg, nb, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    exact if_congr (G.adj_comm x y) rfl rfl

  have count_join (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)}
      (h : Disjoint A B) :
      cnt G (A ∪ B) = cnt G A + cnt G B + 2 * (∑ x ∈ A, deg G B x) := by
    unfold cnt
    rw [sum_union h]
    simp only [cost_join G h, sum_add_distrib]
    rw [cut_symm G B A]
    omega

  have cnt_mono (G : SimpleGraph (Fin n)) {S T : Finset (Fin n)} (st : S ⊆ T) :
      cnt G S ≤ cnt G T := by
    refine le_trans (b := ∑ x ∈ S, deg G T x) (sum_le_sum ?_)
      (sum_le_sum_of_subset_of_nonneg st (fun _ _ _ => Nat.zero_le _))
    intro x _
    exact card_le_card (filter_subset_filter _ st)

  have remove_set (G : SimpleGraph (Fin n)) {H S : Finset (Fin n)} (h : H ⊆ S) :
      cnt G (S \ H) + 2*(∑ x ∈ H, deg G S x) = cnt G S + cnt G H := by
    have dj : Disjoint H (S \ H) := disjoint_sdiff_self_right
    have eq : H ∪ (S \ H) = S := union_sdiff_of_subset h
    have c := count_join G dj
    rw [eq] at c
    have m : (∑ x ∈ H, deg G S x) = cnt G H + ∑ x ∈ H, deg G (S \ H) x := by
      unfold cnt
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      rw [← cost_join G dj,eq]
    omega

  have squares (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
      (∑ v ∈ S, ∑ x ∈ nb G S v, deg G S x) =
      ∑ x ∈ S, deg G S x * deg G S x := by
    unfold nb
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    have eq (v) : (if G.Adj v x then deg G S x else 0) =
        (if G.Adj x v then deg G S x else 0) := if_congr (G.adj_comm v x) rfl rfl
    simp_rw [eq]
    rw [← sum_filter,sum_const,smul_eq_mul]

  have root_out (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
      v ∉ nb G S v := fun h => (mem_filter.mp h).2.ne rfl

  have cnt_insert (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n)
      (hv : v ∉ S) : cnt G (insert v S) = cnt G S + 2 * deg G S v := by
    have c := count_join G (show Disjoint {v} S from disjoint_singleton_left.mpr hv)
    have z : cnt G {v} = 0 := by simp [cnt, deg, nb]
    simpa only [z, zero_add, sum_singleton, singleton_union] using c

  have cnt_even (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
      2 ∣ cnt G S := by
    induction S using Finset.induction_on with
    | empty => simp [cnt]
    | @insert v S hv ih =>
      rw [cnt_insert G S v hv]
      omega

  have size_rest (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n)
      (hv : v ∈ S) : (rest G S v).card + (deg G S v + 1) = S.card := by
    have t := card_sdiff_add_card_eq_card (insert_subset hv (show nb G S v ⊆ S from filter_subset _ _))
    rw [card_insert_of_notMem (root_out G S v)] at t
    exact t

  have cap_rest (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} {j : ℕ}
      (h : Cap G S (j+1)) (v : Fin n) (hv : v ∈ S) : Cap G (rest G S v) j := by
    intro J sub ind
    have ex (x) (hx : x ∈ J) : x ∉ insert v (nb G S v) := (mem_sdiff.mp (sub hx)).2
    have inc : J ⊆ S := sub.trans sdiff_subset
    have miss : v ∉ J := fun hv' => ex v hv' (mem_insert_self _ _)
    have non (x) (hx : x ∈ J) : ¬ G.Adj v x :=
      fun e => ex x hx (mem_insert_of_mem (mem_filter.mpr ⟨inc hx, e⟩))
    have b := h (insert v J) (insert_subset hv inc) (by
      intro x hx y hy e
      rcases mem_insert.mp hx with rfl | hxi
      · rcases mem_insert.mp hy with rfl | hyi
        · exact e.ne rfl
        · exact non _ hyi e
      rcases mem_insert.mp hy with rfl | hyi
      · exact non _ hxi e.symm
      · exact ind _ hxi _ hyi e)
    rw [card_insert_of_notMem miss] at b
    omega

  have degree_of_tri (G : SimpleGraph (Fin n)) {A : Finset (Fin n)}
      {j : ℕ} (ht : NoTri G A) (h : Cap G A j) (v : Fin n) (hv : v ∈ A) :
      deg G A v ≤ j := by
    apply h (nb G A v) (filter_subset _ _)
    intro x hx y hy e
    obtain ⟨xs,vx⟩ := mem_filter.mp hx
    obtain ⟨ys,vy⟩ := mem_filter.mp hy
    exact ht _ hv _ xs _ ys ⟨vx,vy,e⟩

  have tri_step (G : SimpleGraph (Fin n)) (j b : ℕ)
      (ih : ∀ S, NoTri G S → Cap G S j → S.card ≤ b) (A : Finset (Fin n))
      (ht : NoTri G A) (h : Cap G A (j+1)) : A.card ≤ b + (j+1) + 1 := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
    · simp
    have sub : rest G A v ⊆ A := sdiff_subset
    have t := ih (rest G A v) (fun _ x _ y _ z => ht _ (sub x) _ (sub y) _ (sub z))
      (cap_rest G h v hv)
    have d := degree_of_tri G ht h v hv
    have z := size_rest G A v hv
    omega

  /- The triangle-free form of R(3,4) ≤ 9, on an arbitrary induced set. -/
  have ramsey (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
      (ht : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z))
      (h : ∀ J ⊆ A, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → J.card ≤ 3) : A.card ≤ 8 := by
    have zero (S : Finset (Fin n)) (_ : NoTri G S) (hz : Cap G S 0) : S.card ≤ 0 := by
      rcases S.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
      · simp
      have b := hz {v} (singleton_subset_iff.mpr hv) (by simp)
      simp at b
    have one := tri_step G 0 0 zero
    have two := tri_step G 1 2 one
    have nine := tri_step G 2 5 two A ht h
    by_contra! bad
    have order : A.card = 9 := by omega
    have reg (v) (hv : v ∈ A) : deg G A v = 3 := by
      have sub : rest G A v ⊆ A := sdiff_subset
      have t := two (rest G A v) (fun _ x _ y _ z => ht _ (sub x) _ (sub y) _ (sub z))
        (cap_rest G (j := 2) h v hv)
      have d := degree_of_tri G ht h v hv
      have z := size_rest G A v hv
      omega
    have parity := cnt_even G A
    have size : cnt G A = 27 := by
      calc cnt G A = ∑ _v ∈ A, 3 := sum_congr rfl reg
           _ = 27 := by rw [sum_const, smul_eq_mul, order]
    omega

  /- The complementary R(4,3) bound. -/
  have small (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
      (A : Finset (Fin n))
      (h : ∀ J ⊆ A, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → J.card ≤ 2) : A.card ≤ 8 := by
    apply ramsey Gᶜ A
    · intro x hx y hy z hz tri
      have ct : Gᶜ.IsNClique 3 {x,y,z} := is3Clique_triple_iff.mpr tri
      have ind : G.IsNIndepSet 3 {x,y,z} := by simpa only [isNClique_compl] using ct
      have b := h {x,y,z} (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
        (fun a ha b hb e => ind.isIndepSet ha hb e.ne e)
      rw [ind.card_eq] at b
      omega
    · intro J _ ind
      have cl : G.IsClique (J : Set (Fin n)) := by
        rw [← isIndepSet_compl]
        exact fun x hx y hy _ => ind x hx y hy
      by_contra! bad
      exact (CliqueFree.mono (show 4 ≤ J.card by omega) h4) J ⟨cl,rfl⟩

  have remove_vertex (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n)
      (hv : v ∈ S) :
      cnt G (rest G S v) + 2*(∑ x ∈ nb G S v, deg G S x) = cnt G S + cnt G (nb G S v) := by
    unfold rest
    have b := remove_set G (insert_subset hv (show nb G S v ⊆ S from filter_subset _ _))
    rw [sum_insert (root_out G S v), cnt_insert _ _ _ (root_out G S v)] at b
    have d : deg G (nb G S v) v = deg G S v := by
      unfold deg nb
      rw [filter_filter]
      simp
    rw [d] at b
    omega

  have total_remove (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
      (∑ v ∈ S, cnt G (rest G S v)) + 2*(∑ v ∈ S, deg G S v * deg G S v) =
        S.card * cnt G S + ∑ v ∈ S, cnt G (nb G S v) := by
    have b := sum_congr (show S = S from rfl) (remove_vertex G S)
    simp only [sum_add_distrib, ← mul_sum, squares, sum_const, smul_eq_mul] at b
    exact b

  have link_tri (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
      (S : Finset (Fin n)) (v : Fin n) : NoTri G (nb G S v) := by
    intro x hx y hy z hz tri
    have t : G.IsNClique 3 {x,y,z} := is3Clique_triple_iff.mpr tri
    apply h4 (insert v {x,y,z}) (t.insert ?_)
    intro w hw
    have all : {x,y,z} ⊆ nb G S v :=
      insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
    exact (mem_filter.mp (all hw)).2

  have link_cap (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
      {S : Finset (Fin n)} {j : ℕ} (h : Cap G S j) (v : Fin n) :
      cnt G (nb G S v) ≤ deg G S v * j := by
    have sub : nb G S v ⊆ S := filter_subset _ _
    have cap : Cap G (nb G S v) j := fun J st => h J (st.trans sub)
    calc cnt G (nb G S v) ≤ ∑ _ ∈ nb G S v, j :=
           sum_le_sum (degree_of_tri G (link_tri G h4 S v) cap)
         _ = deg G S v * j := by rw [sum_const, smul_eq_mul]

  /- Set d to the number of ordered edges and r to the order. A row at cap j
     bounds 4r² by b r + a d for every induced graph of independence at most j.
     The children at v omit the whole closed neighbourhood of v. We sum the
     preceding row over them and use Cauchy–Schwarz on both remaining orders
     and degrees. This keeps every calculation integral, even for empty sets. -/
  let Row (G : SimpleGraph (Fin n)) (j a b : ℕ) : Prop :=
    ∀ S, Cap G S j → 4 * S.card * S.card ≤ b * S.card + a * cnt G S

  have initial (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4) : Row G 3 4 36 := by
    intro S h
    have b (v : Fin n) (hv : v ∈ S) : 4 * S.card ≤ 36 + 4 * deg G S v := by
      have t := small G h4 (rest G S v) (cap_rest G (j := 2) h v hv)
      have z := size_rest G S v hv
      omega
    have y := sum_le_sum (s := S) b
    simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at y
    unfold cnt
    linarith only [y]

  have sq_sum (S : Finset (Fin n)) (f : Fin n → ℕ) :
      (∑ v ∈ S, f v) * (∑ v ∈ S, f v) ≤ S.card * (∑ v ∈ S, f v * f v) := by
    simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,sq] using
      sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) f

  have moments (G : SimpleGraph (Fin n)) {j a b : ℕ} (prev : Row G j a b)
      (S : Finset (Fin n)) (h : Cap G S (j+1)) :
      let r := S.card
      let d := cnt G S
      let l := ∑ v ∈ S, (rest G S v).card
      let y := ∑ v ∈ S, cnt G (nb G S v)
      l + d + r = r*r ∧ 4*l*l + 2*a*d*d ≤ b*r*l + a*(r*r*d + r*y) := by
    let f (v) := (rest G S v).card
    let l := ∑ v ∈ S, f v
    let d := cnt G S
    let r := S.card
    let y := ∑ v ∈ S, cnt G (nb G S v)
    let p := ∑ v ∈ S, f v * f v
    let q := ∑ v ∈ S, deg G S v * deg G S v
    let e := ∑ v ∈ S, cnt G (rest G S v)
    have tot : e + 2*q = r*d + y := total_remove G S
    have cs1 : l*l ≤ r*p := sq_sum S f
    have cs2 : d*d ≤ r*q := sq_sum S (deg G S)
    have base : 4*p ≤ b*l + a*e := by
      unfold p l e
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun v hv => ?_
      rw [← mul_assoc]
      exact prev _ (cap_rest G h v hv)
    constructor
    · have eq := sum_congr (show S = S from rfl) (size_rest G S)
      simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at eq
      change l + d + r = r*r
      rw [add_assoc]
      exact eq
    · calc 4*l*l + 2*a*d*d = 4*(l*l) + (2*a)*(d*d) := by ring
           _ ≤ 4*(r*p) + (2*a)*(r*q) :=
             Nat.add_le_add (Nat.mul_le_mul_left _ cs1) (Nat.mul_le_mul_left _ cs2)
           _ = r*(4*p) + (2*a)*(r*q) := by ring
           _ ≤ r*(b*l + a*e) + (2*a)*(r*q) :=
             Nat.add_le_add_right (Nat.mul_le_mul_left _ base) _
           _ = b*r*l + a*r*(e+2*q) := by ring
           _ = b*r*l + a*(r*r*d + r*y) := by rw [tot]; ring

  /- The scalar form uses total degree d, total link count y, and four times
      the sum of the orders remaining after deletion, z. -/
  let Test (j a b A B : ℤ) : Prop :=
    ∀ r d y z : ℤ, 0 < r → 0 ≤ d → d ≤ r*34 → y+d ≤ r*298 → y ≤ d*j →
      z*z - (b*r+a*d)*z + 4*a*(d*d-r*d-r*y) ≤ 0 →
        z < (B-4)*r + (A-4)*d

  have apply_test {j a b A B r d y l : ℕ}
      (t : Test j a b A B) (hr : 0 < r) (hd : d ≤ r*34)
      (hy : y+d ≤ r*298) (hjy : y ≤ d*j)
      (eq : l+d+r = r*r)
      (ineq : 4*l*l + 2*a*d*d ≤ b*r*l + a*(r*r*d + r*y)) :
      4*r*r < B*r + A*d := by
    have e : (l : ℤ)+d+r = (r : ℤ)*r := by exact_mod_cast eq
    have m : 4*(l : ℤ)*l + 2*(a : ℤ)*d*d ≤
        (b : ℤ)*r*l + (a : ℤ)*((r : ℤ)*r*d + (r : ℤ)*y) := by exact_mod_cast ineq
    have f := t r d y (4*(l : ℤ)) (by exact_mod_cast hr) (by omega)
      (by exact_mod_cast hd) (by exact_mod_cast hy) (by exact_mod_cast hjy) (by
        have aux := congrArg (fun x : ℤ => (a : ℤ)*d*x) e
        linarith only [m,aux])
    have h : 4*(r : ℤ)*r < (B : ℤ)*r + (A : ℤ)*d := by
      linarith only [f,e]
    exact_mod_cast h

  let Limits (G : SimpleGraph (Fin n)) : Prop :=
    ∀ S v, deg G S v ≤ 34 ∧ deg G S v + cnt G (nb G S v) ≤ 298

  have strict (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
      (lim : Limits G) {j a b A B : ℕ}
      (prev : Row G j a b) (t : Test (j+1 : ℕ) a b A B)
      (S : Finset (Fin n)) (ne : S.Nonempty) (h : Cap G S (j+1)) :
      4*S.card*S.card < B*S.card + A*cnt G S := by
    have m := moments G prev S h
    have d : cnt G S ≤ S.card * 34 := by
      have z := sum_le_sum (s := S) (fun v _ => (lim S v).1)
      rw [sum_const, smul_eq_mul] at z
      exact z
    have y : (∑ v ∈ S, cnt G (nb G S v)) + cnt G S ≤ S.card * 298 := by
      have z := sum_le_sum (s := S) (fun v _ => (lim S v).2)
      rw [sum_add_distrib, sum_const, smul_eq_mul, add_comm] at z
      exact z
    have yj : (∑ v ∈ S, cnt G (nb G S v)) ≤ cnt G S * (j+1) := by
      have z := sum_le_sum (s := S) (fun v _ => link_cap G h4 h v)
      rw [← sum_mul] at z
      exact z
    exact apply_test t (card_pos.mpr ne) d y yj m.1 m.2

  have advance (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
      (lim : Limits G) {j a b A B : ℕ}
      (prev : Row G j a b) (t : Test (j+1 : ℕ) a b A B) :
      Row G (j+1) A B := by
    intro S h
    rcases S.eq_empty_or_nonempty with rfl | ne
    · simp
    exact (strict G h4 lim prev t S ne h).le

  /- To establish each new row, suppose z is at least w = (B−4)r + (A−4)d.
     The first product compares the polynomial in Test at z and at w. The last
     square completes the square in d, using y ≤ j d through j = 10, then
     y + d ≤ 298 r. At j = 14 we expand instead about the endpoint d = 34 r.
     The final row has slope zero, hence gives an upper bound on the order. -/
  have row4 : Test 4 4 36 6 51 := by
    intro r d y z hr _hd hd _hy hjy h
    by_contra! big
    have inc : 0 ≤ (z - (47*r+2*d)) * (z + (47*r+2*d) - (36*r+4*d)) :=
      mul_nonneg (by omega) (by omega)
    linarith only [h, inc, mul_le_mul_of_nonneg_left hjy hr.le, sq_pos_of_pos hr,
      sq_nonneg (24*d-152*r)]

  have row5 : Test 5 6 51 7 76 := by
    intro r d y z hr _hd hd _hy hjy h
    by_contra! big
    have inc : 0 ≤ (z - (72*r+3*d)) * (z + (72*r+3*d) - (51*r+6*d)) :=
      mul_nonneg (by omega) (by omega)
    linarith only [h, inc, mul_le_mul_of_nonneg_left hjy hr.le, sq_pos_of_pos hr,
      sq_nonneg (30*d-297*r)]

  have row6 : Test 6 7 76 8 105 := by
    intro r d y z hr _hd hd _hy hjy h
    by_contra! big
    have inc : 0 ≤ (z - (101*r+4*d)) * (z + (101*r+4*d) - (76*r+7*d)) :=
      mul_nonneg (by omega) (by omega)
    linarith only [h, inc, mul_le_mul_of_nonneg_left hjy hr.le, sq_pos_of_pos hr,
      sq_nonneg (32*d-399*r)]

  have row7 : Test 7 8 105 9 138 := by
    intro r d y z hr _hd hd _hy hjy h
    by_contra! big
    have inc : 0 ≤ (z - (134*r+5*d)) * (z + (134*r+5*d) - (105*r+8*d)) :=
      mul_nonneg (by omega) (by omega)
    linarith only [h, inc, mul_le_mul_of_nonneg_left hjy hr.le, sq_pos_of_pos hr,
      sq_nonneg (34*d-513*r)]

  have row8 : Test 8 9 138 10 176 := by
    intro r d y z hr _hd hd _hy hjy h
    by_contra! big
    have inc : 0 ≤ (z - (172*r+6*d)) * (z + (172*r+6*d) - (138*r+9*d)) :=
      mul_nonneg (by omega) (by omega)
    linarith only [h, inc, mul_le_mul_of_nonneg_left hjy hr.le, sq_pos_of_pos hr,
      sq_nonneg (36*d-636*r)]

  have row9 : Test 9 10 176 11 218 := by
    intro r d y z hr _hd hd _hy hjy h
    by_contra! big
    have inc : 0 ≤ (z - (214*r+7*d)) * (z + (214*r+7*d) - (176*r+10*d)) :=
      mul_nonneg (by omega) (by omega)
    linarith only [h, inc, mul_le_mul_of_nonneg_left hjy hr.le, sq_pos_of_pos hr,
      sq_nonneg (38*d-776*r)]

  have row10 : Test 10 11 218 12 264 := by
    intro r d y z hr _hd hd _hy hjy h
    by_contra! big
    have inc : 0 ≤ (z - (260*r+8*d)) * (z + (260*r+8*d) - (218*r+11*d)) :=
      mul_nonneg (by omega) (by omega)
    linarith only [h, inc, mul_le_mul_of_nonneg_left hjy hr.le, sq_pos_of_pos hr,
      sq_nonneg (40*d-928*r)]

  have row11 : Test 11 12 264 12 341 := by
    intro r d y z hr _hd hd hy _hjy h
    by_contra! big
    have inc : 0 ≤ (z - (337*r+8*d)) * (z + (337*r+8*d) - (264*r+12*d)) :=
      mul_nonneg (by omega) (by omega)
    linarith only [h, inc, mul_le_mul_of_nonneg_left hy hr.le, sq_pos_of_pos hr,
      sq_nonneg (32*d-764*r)]

  have row12 : Test 12 12 341 12 423 := by
    intro r d y z hr _hd hd hy _hjy h
    by_contra! big
    have inc : 0 ≤ (z - (419*r+8*d)) * (z + (419*r+8*d) - (341*r+12*d)) :=
      mul_nonneg (by omega) (by omega)
    linarith only [h, inc, mul_le_mul_of_nonneg_left hy hr.le, sq_pos_of_pos hr,
      sq_nonneg (32*d-1052*r)]

  have row13 : Test 13 12 423 12 513 := by
    intro r d y z hr _hd hd hy _hjy h
    by_contra! big
    have inc : 0 ≤ (z - (509*r+8*d)) * (z + (509*r+8*d) - (423*r+12*d)) :=
      mul_nonneg (by omega) (by omega)
    linarith only [h, inc, mul_le_mul_of_nonneg_left hy hr.le, sq_pos_of_pos hr,
      sq_nonneg (32*d-1348*r)]

  have row14 : Test 14 12 513 0 1024 := by
    intro r d y z hr _hd hd hy _hjy h
    by_contra! big
    have inc : 0 ≤ (z - (1020*r-4*d)) * (z + (1020*r-4*d) - (513*r+12*d)) :=
      mul_nonneg (by omega) (by omega)
    linarith only [h, inc, mul_le_mul_of_nonneg_left hy hr.le, sq_pos_of_pos hr,
      sq_nonneg (d-34*r),
      mul_le_mul_of_nonneg_left hd hr.le]

  /- The degree and link budgets on 258 or more vertices force an independent
      set of at least 15 vertices. -/
  have large (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4) (hn : 258 ≤ n)
      (hd : ∀ v, (univ.filter (G.Adj v)).card ≤ 34)
      (link : ∀ v, (univ.filter (G.Adj v)).card +
        (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤ 298) :
      15 ≤ G.indepNum := by
    have lim : Limits G := by
      intro S v
      have sub : nb G S v ⊆ nb G univ v := filter_subset_filter _ (subset_univ _)
      have d : deg G S v ≤ deg G univ v := card_le_card sub
      exact ⟨d.trans (hd v), (Nat.add_le_add d (cnt_mono G sub)).trans (link v)⟩
    have h3row := initial G h4
    have h4row : Row G 4 6 51 := advance G h4 lim h3row row4
    have h5row : Row G 5 7 76 := advance G h4 lim h4row row5
    have h6row : Row G 6 8 105 := advance G h4 lim h5row row6
    have h7row : Row G 7 9 138 := advance G h4 lim h6row row7
    have h8row : Row G 8 10 176 := advance G h4 lim h7row row8
    have h9row : Row G 9 11 218 := advance G h4 lim h8row row9
    have h10row : Row G 10 12 264 := advance G h4 lim h9row row10
    have h11row : Row G 11 12 341 := advance G h4 lim h10row row11
    have h12row : Row G 12 12 423 := advance G h4 lim h11row row12
    have h13row : Row G 13 12 513 := advance G h4 lim h12row row13
    by_contra! smallInd
    have cap : Cap G univ 14 := by
      intro J _ ind
      have t : G.IsIndepSet (J : Set (Fin n)) := fun x hx y hy _ => ind x hx y hy
      exact t.card_le_indepNum.trans (by omega)
    have ne : (univ : Finset (Fin n)).Nonempty := card_pos.mp (by
      rw [card_univ,Fintype.card_fin]
      omega)
    have bad := strict G h4 lim h13row (A := 0) (B := 1024) row14 univ ne cap
    rw [card_univ, Fintype.card_fin, zero_mul, add_zero] at bad
    exact (not_lt_of_ge (Nat.mul_le_mul_right n (show 1024 ≤ 4*n by omega))) bad
  exact ⟨ramsey, small, large⟩

theorem ramsey {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (ht : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z))
    (h : ∀ J ⊆ A, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → J.card ≤ 3) : A.card ≤ 8 :=
  (bounds (n := n)).1 G A ht h

theorem small {n : ℕ} (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (A : Finset (Fin n))
    (h : ∀ J ⊆ A, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → J.card ≤ 2) : A.card ≤ 8 :=
  (bounds (n := n)).2.1 G h4 A h

theorem large {n : ℕ} (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4) (hn : 258 ≤ n)
    (hd : ∀ v, (univ.filter (G.Adj v)).card ≤ 34)
    (link : ∀ v, (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤ 298) :
    15 ≤ G.indepNum :=
  (bounds (n := n)).2.2 G h4 hn hd link

end Alpha35

namespace Cost35

/-
Adapt the scalar estimates in Cost34 of receipt 178204, using the link
bounds of @Brian-Otten and @liwenbo92 and the parent's ordered-edge
accounting adapted from @jasperg619. Start with the same quadratics
through cap five. From cap six the slope is 492. At cap eight and beyond
the allowed cost depends on the actual link budget B.
-/
-- A concave quadratic is bounded below by its smaller endpoint value.
private lemma endpoints (A B C t u : ℤ) (ha : 0 ≤ A) (ht : 0 ≤ t) (hu : t ≤ u)
    (hc : 0 ≤ C) (he : 0 ≤ C + B * u - A * u^2) :
    0 ≤ C + B * t - A * t^2 := by
  by_cases hb : 0 ≤ B - A * t
  · linarith only [hc, mul_nonneg ht hb]
  have hk : 0 ≤ A * t + A * u - B := by
    linarith only [hb, mul_nonneg ha (ht.trans hu)]
  linarith only [he, mul_nonneg (sub_nonneg.mpr hu) hk]

-- Complete two squares, retaining integral coefficients in the certificate.
set_option maxHeartbeats 800000 in
private lemma quadratic (A B C D E K r h : ℤ) (ha : 0 < A) (hd : 0 < 4*A*C - B^2)
    (hk : 0 ≤ (4*A*C - B^2)*K - C*D^2 + B*D*E - A*E^2) :
    0 ≤ A*r^2 + B*r*h + C*h^2 + D*r + E*h + K := by
  have hp : 0 < 4*A := mul_pos (by decide) ha
  refine nonneg_of_mul_nonneg_right ?_ (mul_pos hp hd)
  calc
    0 ≤ (4*A*C - B^2) * (2*A*r + B*h + D)^2 +
        ((4*A*C - B^2)*h + 2*A*E - B*D)^2 +
        4*A*((4*A*C - B^2)*K - C*D^2 + B*D*E - A*E^2) :=
      add_nonneg (add_nonneg (mul_nonneg hd.le (sq_nonneg _)) (sq_nonneg _))
        (mul_nonneg hp.le hk)
    _ = _ := by ring

-- The three degree caps give two positive quadratic forms each.
set_option maxHeartbeats 800000 in
private lemma four (r h t f g : ℤ) (ht : 0 ≤ t) (hd : h + t ≤ 13)
    (hf : f ≤ 4*h) (hg : 2*g ≤ 2*f + t*t) :
    1 * (4*r^2 + 136*r - 3850) + 2 * (2*f + 8*g) + (2-1)*2*r*(5*h+t) ≤
      2 * (10*(r-1-h)*(r-1-h-9) + 20*h*h + 4*(h+1)*t) := by
  have h0 := quadratic 8 (-25) 30 (-178) 70 2025 r h (by decide) (by decide) (by decide)
  have h1 := quadratic 8 (-24) 22 (-191) 222 1401 r h (by decide) (by decide) (by decide)
  have hx := endpoints 8 (8*(h+1) - 2*r)
    (2*(8*r^2 - 25*r*h + 30*h^2 - 178*r + 70*h + 2025))
    t (13-h) (by decide) ht (by omega) (by linarith only [h0]) (by linarith only [h1])
  linarith only [hf, hg, hx]

set_option maxHeartbeats 800000 in
private lemma five (r h t f g : ℤ) (ht : 0 ≤ t) (hd : h + t ≤ 19)
    (hf : f ≤ 5*h) (hg : 2*g ≤ 2*f + t*t) :
    2 * (r^2 + 372*r - 11402) + 3 * (2*f + 8*g) + (3-2)*2*r*(5*h+t) ≤
      3 * (4*(r-1-h)^2 + 136*(r-1-h) - 3850 + 20*h*h + 4*(h+1)*t) := by
  have h0 := quadratic 5 (-17) 36 (-180) (-267) 5429 r h (by decide) (by decide) (by decide)
  have h1 := quadratic 5 (-16) 24 (-199) 69 3377 r h (by decide) (by decide) (by decide)
  have hx := endpoints 12 (12*(h+1) - 2*r)
    (2*(5*r^2 - 17*r*h + 36*h^2 - 180*r - 267*h + 5429))
    t (19-h) (by decide) ht (by omega) (by linarith only [h0]) (by linarith only [h1])
  linarith only [hf, hg, hx]

set_option maxHeartbeats 800000 in
private lemma six (r h t f g : ℤ) (ht : 0 ≤ t) (hd : h + t ≤ 26)
    (hf : f ≤ 6*h) (hg : g ≤ 6*(h+t)) :
    11 * (492*r - 18896) + 12 * (2*f + 8*g) + (12-11)*2*r*(5*h+t) ≤
      12 * ((r-1-h)^2 + 372*(r-1-h) - 11402 + 20*h*h + 4*(h+1)*t) := by
  have h0 := quadratic 6 (-17) 126 (-486) (-2580) 33290 r h (by decide) (by decide) (by decide)
  have h1 := quadratic 3 (-8) 51 (-256) (-846) 13213 r h (by decide) (by decide) (by decide)
  have hx := endpoints 0 (48*(h+1) - 2*r - 576)
    (2*(6*r^2 - 17*r*h + 126*h^2 - 486*r - 2580*h + 33290))
    t (26-h) (by decide) ht (by omega) (by linarith only [h0]) (by linarith only [h1])
  linarith only [hf, hg, hx]

-- At cap seven the t coefficient changes sign at h = 13.
set_option maxHeartbeats 800000 in
private lemma seven (h t f g : ℤ) (ht : 0 ≤ t) (hd : h+t ≤ 33)
    (hf : f ≤ 7*h) (hm : 2*f ≤ h*h) (hg : g ≤ 7*(h+t)) :
    492*(h+1) - 20*h*h - 4*(h+1)*t + 2*f + 8*g ≤ 4444 := by
  by_cases hb : 13 ≤ h
  · linarith only [hf, hg, sq_nonneg (20*h-281), mul_nonneg (sub_nonneg.mpr hb) ht]
  · have hp := mul_nonneg (show 0 ≤ 13-h by omega) (show 0 ≤ 33-h-t by omega)
    linarith only [hm, hg, sq_nonneg (15*h-182), hp]

-- At larger caps use the two Mantel bounds up to degree 29.
-- At degree 30 and above the link bound pays for the excess.
set_option maxHeartbeats 800000 in
private lemma later (B C h t f g : ℤ) (hc : 1132 ≤ C) (hc' : 571+2*B ≤ C)
    (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hm : 2*f ≤ h*h) (hg : 2*g ≤ 2*f + t*t) (hB : g+3*h+t+1 ≤ B) :
    492*(h+1) - 20*h*h - 4*(h+1)*t + 2*f + 8*g ≤ 4*C := by
  by_cases hd : h+t ≤ 29
  · have hx := endpoints 4 (4*(h+1)) (4036 - 492*h + 15*h^2)
      t (29-h) (by decide) ht (by omega)
      (by linarith only [sq_nonneg (5*h-82)])
      (by linarith only [sq_nonneg (7*h-74)])
    linarith only [hm, hg, hx, hc]
  · have hx := mul_nonneg (show 0 ≤ h+3 by omega) (show 0 ≤ t+h-30 by omega)
    linarith only [hm, hB, hc', hx, sq_nonneg (h-12)]

/- Integral potential and multipliers for one deletion, together with
    the resulting restrictions on order and independence number. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma bounds (B : ℕ) :
    ∃ (P : ℕ → ℕ → ℤ) (a b : ℕ → ℤ),
      (∀ s : ℕ, 0 < a s) ∧
      (∀ s : ℕ, 0 < b s) ∧
      (∀ s : ℕ, 3 ≤ s → P s 0 ≤ 0) ∧
      (∀ r : ℕ, P 3 r = 10 * (r : ℤ) * ((r : ℤ) - 9)) ∧
      (∀ s r h t f g : ℕ, 4 ≤ s → h+1 ≤ r → h+t ≤ 33 →
        (s=4 → h+t ≤ 13) → (s=5 → h+t ≤ 19) → (s=6 → h+t ≤ 26) →
        f ≤ s*h → 2*f ≤ h*h → g ≤ s*(h+t) → 2*g ≤ 2*f+t*t → g+3*h+t+1 ≤ B →
        b s * P s r + a s * (2*(f:ℤ) + 8*g) + (a s - b s) * 2*r*(5*(h:ℤ)+t) ≤
          a s * (P (s-1) (r-1-h) + 20*(h:ℤ)*h + 4*((h:ℤ)+1)*t)) ∧
      (∀ n i E M : ℕ, 258 ≤ n → 15 ≤ i → i ≤ 20 → B + 4*n ≤ 1330 →
        E + 4*M + 4*i*i ≤ 14*n + (4*B+180)*i →
        P (34-i) (n-i) ≤ 2 * (↑(E+4*M) : ℤ) →
        M + 4*n + i*i ≤ (B+43)*i →
        (∀ L β : ℤ, (∀ h t f g : ℕ, h+1 ≤ n-i → h+t ≤ 33 →
          2*f ≤ h*h → 2*g ≤ 2*f+t*t → g+3*h+t+1 ≤ B → (h+t=33 → f=0) →
          4*L + 2*((n-i:ℕ):ℤ)*((h:ℤ)+t) + 4*β*h + (2*(f:ℤ)+8*g) ≤
            P (34-i-1) (n-i-1-h) + 20*(h:ℤ)*h + 4*((h:ℤ)+1)*t) →
          ((n-i:ℕ):ℤ)*L ≤ (2*((n-i:ℕ):ℤ)-β)*M) →
        n ≤ 262 ∧ 332*n + 358*i + 2*i*i ≤ 93072) := by
  let C : ℤ := max 1132 (571 + 2*(B : ℤ))
  have hc : 1132 ≤ C := le_max_left _ _
  have hc' : 571+2*(B:ℤ) ≤ C := le_max_right _ _
  let P (s r : ℕ) : ℤ :=
    if s = 3 then 10 * (r : ℤ) * (r - 9 : ℤ)
    else if s = 4 then 4 * (r : ℤ)^2 + 136 * r - 3850
    else if s = 5 then (r : ℤ)^2 + 372 * r - 11402
    else if s = 6 then 492 * (r : ℤ) - 18896
    else 492 * (r : ℤ) - 23340 - 4*C*((s:ℤ)-7)
  let a (s : ℕ) : ℤ :=
    if s = 4 then 2 else if s = 5 then 3 else if s = 6 then 12 else 1
  let b (s : ℕ) : ℤ :=
    if s = 5 then 2 else if s = 6 then 11 else 1
  have tail_eq (s r : ℕ) (hs : 7 ≤ s) :
      P s r = 492 * (r : ℤ) - 23340 - 4*C*((s:ℤ)-7) := by
    unfold P
    split_ifs <;> omega
  refine ⟨P, a, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    unfold a
    split_ifs <;> decide
  · intro s
    unfold b
    split_ifs <;> decide
  · intro s hs
    by_cases h : 7 ≤ s
    · rw [tail_eq _ _ h, Nat.cast_zero]
      have x := mul_nonneg (show 0 ≤ 4*C by omega) (show 0 ≤ (s:ℤ)-7 by omega)
      linarith only [x]
    · have h6 : s ≤ 6 := by omega
      interval_cases s <;> norm_num [P]
  · intro r
    rfl
  · intro s r h t f g hs hr hd h4 h5 h6 hf hm hg ht hB
    have hr' : ((r-1-h : ℕ) : ℤ) = (r : ℤ) - 1 - h := by omega
    have ht' : 0 ≤ (t : ℤ) := by omega
    zify at hd hf hm hg ht hB
    rcases show s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ 8 ≤ s by omega with
      rfl | rfl | rfl | rfl | hs8
    · have hx := four r h t f g ht' (by omega) hf ht
      rw [← hr'] at hx
      exact hx
    · have hx := five r h t f g ht' (by omega) hf ht
      rw [← hr'] at hx
      exact hx
    · have hx := six r h t f g ht' (by omega) hf hg
      rw [← hr'] at hx
      exact hx
    · have hx := seven h t f g ht' hd hf hm hg
      change 1 * (492 * (r : ℤ) - 23340 - 4*C*(7-7)) + 1 * (2*(f:ℤ) + 8*g) +
        (1-1) * 2*r*(5*(h:ℤ)+t) ≤
        1 * (492 * ((r-1-h : ℕ) : ℤ) - 18896 + 20*(h:ℤ)*h + 4*((h:ℤ)+1)*t)
      rw [hr']
      linarith only [hx]
    · have ha : a s = 1 := by unfold a; split_ifs <;> omega
      have hb : b s = 1 := by unfold b; split_ifs <;> omega
      have hs' : ((s-1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
      have hx := later B C h t f g hc hc' (by omega) ht' hm ht hB
      rw [ha, hb, tail_eq s r (by omega), tail_eq (s-1) (r-1-h) (by omega), hs', hr']
      linarith only [hx]
  · intro n i E M hn hi hj hlink hu pay _ _
    have he : ((n-i : ℕ) : ℤ) = (n : ℤ) - i := by omega
    have hs : ((34-i : ℕ) : ℤ) = 34 - (i : ℤ) := by omega
    rw [tail_eq (34-i) (n-i) (by omega), he, hs] at pay
    push_cast at pay
    zify at hn hi hj hlink hu
    have qi : 0 ≤ (i:ℤ) := by omega
    have gap : 116*(n:ℤ) + (C-213-2*(B:ℤ))*i + 2*(i:ℤ)*i ≤ 5835 + 27*C := by
      linarith only [pay, hu]
    have bound : n ≤ 262 := by
      by_contra! big
      have eq : C = 1132 := max_eq_left (by omega)
      have co : 363 ≤ C-213-2*(B:ℤ) := by omega
      have nn : (263 : ℤ) ≤ n := by omega
      have ii := mul_self_le_mul_self (by decide : (0 : ℤ) ≤ 15) hi
      linarith only [gap, eq, hi, nn, mul_le_mul_of_nonneg_right co qi, ii]
    have cn : C ≤ 3231 - 8*(n:ℤ) := max_le (by omega) (by omega)
    have co : 358 ≤ C-213-2*(B:ℤ) := by omega
    have res : 332*(n:ℤ) + 358*i + 2*(i:ℤ)*i ≤ 93072 := by
      linarith only [gap, cn, mul_le_mul_of_nonneg_right co qi]
    exact ⟨bound, by exact_mod_cast res⟩

end Cost35

namespace Cost35

/-
Adapt the parent and Cost34 in the sibling proof. The original link
bounds are due to @Brian-Otten and @liwenbo92, and the parent adapts
the counting argument of @jasperg619. For this second potential take
the ratio 7/6 at cap six. At the last pivot keep the marked count
separate, so that the ordinary edge count cancels.
-/
set_option maxHeartbeats 800000 in
private lemma six127 (r h t f g : ℤ) (ht : 0 ≤ t) (hd : h+t ≤ 26)
    (hf : f ≤ 6*h) (hg : g ≤ 6*(h+t)) :
    6 * (508*r - 19776) + 7 * (2*f + 8*g) + (7-6)*2*r*(5*h+t) ≤
      7 * ((r-1-h)^2 + 372*(r-1-h) - 11402 + 20*h*h + 4*(h+1)*t) := by
  have h0 := quadratic 7 (-24) 147 (-458) (-3010) 36245 r h (by decide) (by decide) (by decide)
  have h1 := quadratic 7 (-22) 119 (-510) (-1974) 28237 r h (by decide) (by decide) (by decide)
  have hx := endpoints 0 (28*(h+1) - 2*r - 336)
    (7*r^2 - 24*r*h + 147*h^2 - 458*r - 3010*h + 36245)
    t (26-h) (by decide) ht (by omega) (by linarith only [h0]) (by linarith only [h1])
  linarith only [hf, hg, hx]

set_option maxHeartbeats 800000 in
private lemma seven127 (h t f g : ℤ) (ht : 0 ≤ t) (hd : h+t ≤ 33)
    (hf : f ≤ 7*h) (hm : 2*f ≤ h*h) (hg : g ≤ 7*(h+t)) :
    508*(h+1) - 20*h*h - 4*(h+1)*t + 2*f + 8*g ≤ 4688 := by
  by_cases hb : 13 ≤ h
  · linarith only [hf, hg, sq_nonneg (20*h-289), mul_nonneg (sub_nonneg.mpr hb) ht]
  · have hp := mul_nonneg (show 0 ≤ 13-h by omega) (show 0 ≤ 33-h-t by omega)
    linarith only [hm, hg, sq_nonneg (15*h-190), hp]

-- The two roots of the last quadratic lie between 12 and 13 inclusive.
set_option maxHeartbeats 800000 in
private lemma later127 (B C h t f g : ℤ) (hc : 1204 ≤ C) (hc' : 608+2*B ≤ C)
    (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hm : 2*f ≤ h*h) (hg : 2*g ≤ 2*f + t*t) (hB : g+3*h+t+1 ≤ B) :
    508*(h+1) - 20*h*h - 4*(h+1)*t + 2*f + 8*g ≤ 4*C := by
  by_cases hd : h+t ≤ 30
  · have hx := endpoints 4 (4*(h+1)) (4308 - 508*h + 15*h^2)
      t (30-h) (by decide) ht (by omega)
      (by linarith only [sq_nonneg (15*h-254)])
      (by linarith only [sq_nonneg (7*h-76)])
    linarith only [hm, hg, hx, hc]
  · have hx := mul_nonneg (show 0 ≤ h+3 by omega) (show 0 ≤ t+h-31 by omega)
    have hi : 0 ≤ (h-12)*(15*h-192) := by
      by_cases h12 : h ≤ 12
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    linarith only [hm, hB, hc', hx, hi]

-- The last pivot has a variable target. In the first case bound t by
-- 32-h. At degree 33 every marked neighbour sees the same outside point.
set_option maxHeartbeats 1200000 in
private lemma last127 (P : ℕ → ℕ → ℤ)
    (tail : ∀ s r : ℕ, 7 ≤ s → P s r = 508*(r:ℤ)-24464-4816*((s:ℤ)-7))
    (s r B H : ℕ) (A L β : ℤ) (hs : 8 ≤ s) (hr : 72 ≤ r) (limit : B ≤ H)
    (atRoot : 127*((r:ℤ)-1) - 6116 - 1204*((s:ℤ)-8) = A)
    (d32 : (127+β-35)^2 ≤ 15*(A-2*((H:ℤ)-1)+96-16*(r:ℤ)-L))
    (d33 : (127+β-98)^2 ≤ 6*(2*(A-1056-L)-33*(r:ℤ))) :
    ∀ h t f g : ℕ, h+1 ≤ r → h+t ≤ 33 → 2*f ≤ h*h → 2*g ≤ 2*f+t*t →
      g+3*h+t+1 ≤ B → (h+t=33 → f=0) →
      4*L + 2*(r:ℤ)*((h:ℤ)+t) + 4*β*h + (2*(f:ℤ)+8*g) ≤
        P (s-1) (r-1-h) + 20*(h:ℤ)*h + 4*((h:ℤ)+1)*t := by
  intro h t f g room hd hm hg hB special
  have val : P (s-1) (r-1-h) = 4*(A-127*(h:ℤ)) := by
    have sr : ((s-1:ℕ):ℤ) = (s:ℤ)-1 := by omega
    have rr : ((r-1-h:ℕ):ℤ) = (r:ℤ)-1-h := by omega
    rw [tail _ _ (by omega), sr, rr]
    linarith only [atRoot]
  rw [val]
  have bound := hB.trans limit
  by_cases small : h+t ≤ 32
  · have hp := mul_nonneg (show (0:ℤ) ≤ (r:ℤ)-2*(h:ℤ)-6 by omega)
      (show (0:ℤ) ≤ 32-(h:ℤ)-t by omega)
    zify at hm bound
    linarith only [hm, bound, hp, d32, sq_nonneg (15*(h:ℤ)-2*(127+β-35))]
  · have zero := special (by omega)
    have eq : (t:ℤ) = 33-(h:ℤ) := by omega
    zify at zero hg
    rw [eq] at hg ⊢
    linarith only [zero, hg, d33, sq_nonneg (6*(h:ℤ)-(127+β-98))]

-- The maximum defining C works for every B in the transfer statement.
-- At the final comparison the bound B ≤ 298 gives C = 1204.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4400000 in
lemma bounds127 (B : ℕ) :
    ∃ (P : ℕ → ℕ → ℤ) (a b : ℕ → ℤ),
      (∀ s : ℕ, 0 < a s) ∧
      (∀ s : ℕ, 0 < b s) ∧
      (∀ s : ℕ, 3 ≤ s → P s 0 ≤ 0) ∧
      (∀ r : ℕ, P 3 r = 10 * (r : ℤ) * ((r : ℤ) - 9)) ∧
      (∀ s r h t f g : ℕ, 4 ≤ s → h+1 ≤ r → h+t ≤ 33 →
        (s=4 → h+t ≤ 13) → (s=5 → h+t ≤ 19) → (s=6 → h+t ≤ 26) →
        f ≤ s*h → 2*f ≤ h*h → g ≤ s*(h+t) → 2*g ≤ 2*f+t*t → g+3*h+t+1 ≤ B →
        b s * P s r + a s * (2*(f:ℤ) + 8*g) + (a s - b s) * 2*r*(5*(h:ℤ)+t) ≤
          a s * (P (s-1) (r-1-h) + 20*(h:ℤ)*h + 4*((h:ℤ)+1)*t)) ∧
      (∀ n i E M : ℕ, 258 ≤ n → 15 ≤ i → i ≤ 20 → B + 4*n ≤ 1330 →
        E + 4*M + 4*i*i ≤ 14*n + (4*B+180)*i →
        P (34-i) (n-i) ≤ 2 * (↑(E+4*M) : ℤ) →
        M + 4*n + i*i ≤ (B+43)*i →
        (∀ L β : ℤ, (∀ h t f g : ℕ, h+1 ≤ n-i → h+t ≤ 33 →
          2*f ≤ h*h → 2*g ≤ 2*f+t*t → g+3*h+t+1 ≤ B → (h+t=33 → f=0) →
          4*L + 2*((n-i:ℕ):ℤ)*((h:ℤ)+t) + 4*β*h + (2*(f:ℤ)+8*g) ≤
            P (34-i-1) (n-i-1-h) + 20*(h:ℤ)*h + 4*((h:ℤ)+1)*t) →
          ((n-i:ℕ):ℤ)*L ≤ (2*((n-i:ℕ):ℤ)-β)*M) →
        120*n + 8*n*i + 2*i*i ≤ 38624 + 1673*i ∧
          ¬(n=259 ∧ i=17) ∧ ¬(n=261 ∧ i=16)) := by
  let C : ℤ := max 1204 (608 + 2*(B : ℤ))
  have hc : 1204 ≤ C := le_max_left _ _
  have hc' : 608+2*(B:ℤ) ≤ C := le_max_right _ _
  let P (s r : ℕ) : ℤ :=
    if s = 3 then 10 * (r : ℤ) * (r - 9 : ℤ)
    else if s = 4 then 4 * (r : ℤ)^2 + 136 * r - 3850
    else if s = 5 then (r : ℤ)^2 + 372 * r - 11402
    else if s = 6 then 508 * (r : ℤ) - 19776
    else 508 * (r : ℤ) - 24464 - 4*C*((s:ℤ)-7)
  let a (s : ℕ) : ℤ :=
    if s = 4 then 2 else if s = 5 then 3 else if s = 6 then 7 else 1
  let b (s : ℕ) : ℤ :=
    if s = 5 then 2 else if s = 6 then 6 else 1
  have tail_eq (s r : ℕ) (hs : 7 ≤ s) :
      P s r = 508 * (r : ℤ) - 24464 - 4*C*((s:ℤ)-7) := by
    unfold P
    split_ifs <;> omega
  refine ⟨P, a, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    unfold a
    split_ifs <;> decide
  · intro s
    unfold b
    split_ifs <;> decide
  · intro s hs
    by_cases h : 7 ≤ s
    · rw [tail_eq _ _ h, Nat.cast_zero]
      have x := mul_nonneg (show 0 ≤ 4*C by omega) (show 0 ≤ (s:ℤ)-7 by omega)
      linarith only [x]
    · have h6 : s ≤ 6 := by omega
      interval_cases s <;> norm_num [P]
  · intro r
    rfl
  · intro s r h t f g hs hr hd h4 h5 h6 hf hm hg ht hB
    have hr' : ((r-1-h : ℕ) : ℤ) = (r : ℤ) - 1 - h := by omega
    have ht' : 0 ≤ (t : ℤ) := by omega
    zify at hd hf hm hg ht hB
    rcases show s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ 8 ≤ s by omega with
      rfl | rfl | rfl | rfl | hs8
    · have hx := four r h t f g ht' (by omega) hf ht
      rw [← hr'] at hx
      exact hx
    · have hx := five r h t f g ht' (by omega) hf ht
      rw [← hr'] at hx
      exact hx
    · have hx := six127 r h t f g ht' (by omega) hf hg
      rw [← hr'] at hx
      exact hx
    · have hx := seven127 h t f g ht' hd hf hm hg
      change 1 * (508 * (r : ℤ) - 24464 - 4*C*(7-7)) + 1 * (2*(f:ℤ) + 8*g) +
        (1-1) * 2*r*(5*(h:ℤ)+t) ≤
        1 * (508 * ((r-1-h : ℕ) : ℤ) - 19776 + 20*(h:ℤ)*h + 4*((h:ℤ)+1)*t)
      rw [hr']
      linarith only [hx]
    · have ha : a s = 1 := by unfold a; split_ifs <;> omega
      have hb : b s = 1 := by unfold b; split_ifs <;> omega
      have hs' : ((s-1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
      have hx := later127 B C h t f g hc hc' (by omega) ht' hm ht hB
      rw [ha, hb, tail_eq s r (by omega), tail_eq (s-1) (r-1-h) (by omega), hs', hr']
      linarith only [hx]
  · intro n i E M hn hi hj hlink hu pay marks finalStep
    have eq : C = 1204 := max_eq_left (by omega)
    have tail (s r : ℕ) (hs : 7 ≤ s) :
        P s r = 508*(r:ℤ)-24464-4816*((s:ℤ)-7) := by
      rw [tail_eq s r hs, eq]
      ring
    refine ⟨?_, ?_, ?_⟩
    · have he : ((n-i:ℕ):ℤ) = (n:ℤ)-i := by omega
      have hs : ((34-i:ℕ):ℤ) = 34-(i:ℤ) := by omega
      rw [tail (34-i) (n-i) (by omega), he, hs] at pay
      push_cast at pay
      zify at hlink hu
      have qi : 0 ≤ (i:ℤ) := by omega
      have hni := mul_le_mul_of_nonneg_right hlink qi
      have res : 120*(n:ℤ) + 8*(n:ℤ)*i + 2*(i:ℤ)*i ≤ 38624 + 1673*(i:ℤ) := by
        linarith only [pay, hu, hni]
      exact_mod_cast res
    · rintro ⟨rfl,rfl⟩
      have m : M ≤ 4404 := by omega
      have z := finalStep 8050 44
        (last127 P tail 17 242 B 294 13655 8050 44 (by decide) (by decide)
          (by omega) (by decide) (by decide) (by decide))
      norm_num at z
      omega
    · rintro ⟨rfl,rfl⟩
      have m : M ≤ 3964 := by omega
      have z := finalStep 7428 31
        (last127 P tail 18 245 B 286 12832 7428 31 (by decide) (by decide)
          (by omega) (by decide) (by decide) (by decide))
      norm_num at z
      omega

end Cost35

/-
Extend the deletion argument of Mark34 in receipt 178204 to a
triangle-free set of size 35. The parent develops link inequalities
of @Brian-Otten and @liwenbo92 and counting identities adapted from
@jasperg619. We retain the link bound as a function of the order.
The graph argument is independent of the particular potential used.
-/
namespace Mark35

-- At the final pivot charge the ordinary degree and the marked degree
-- separately. Reindex the weighted neighbourhood sums after adding.
private lemma end_cost (L β Q : ℤ) (r h t f g E M E' M' U V : ℕ)
    (point : 4*L + 2*(r:ℤ)*((h:ℤ)+t) + 4*β*h + (2*(f:ℤ)+8*g) ≤
      Q + 20*(h:ℤ)*h + 4*((h:ℤ)+1)*t)
    (sm : Q ≤ 2*(↑(E' + 4*M') : ℤ))
    (e : E' + 2*U + 2*t = E + f)
    (m : M' + 2*V ≤ M + g) :
    4*L + 2*(r:ℤ)*(↑(h+t) : ℤ) + 4*β*h + 4*(↑(U+4*V) : ℤ) ≤
      2*(↑(E+4*M) : ℤ) + 4*(↑(h*(h+t+4*h)) : ℤ) := by
  have e' : (E' : ℤ) + 2*U + 2*t = E + (f:ℤ) := by exact_mod_cast e
  have m' : (M' : ℤ) + 2*V ≤ M + (g:ℤ) := by exact_mod_cast m
  push_cast at sm ⊢
  linarith only [point, sm, e', m']

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bef1012e776036bc39043545138ad421ee628c4c/reductions/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.lean
-- Reuse the counting conventions in marked_budget and cut_necessary.
-- The count of a set is the number of ordered adjacent pairs in it.

/-- Weighted cost of a single child. All edge counts f and g are ordered. -/
private lemma child_cost (a b P Q : ℤ) (ha : 0 < a) (r h t f g E M E' M' U V : ℕ)
    (point : b*P + a*(2*(f:ℤ) + 8*g) + (a-b)*2*r*(5*(h:ℤ)+t) ≤
      a*(Q + 20*(h:ℤ)*h + 4*((h:ℤ)+1)*t))
    (sm : Q ≤ 2*(↑(E' + 4*M') : ℤ))
    (e : E' + 2*U + 2*t = E + f)
    (m : M' + 2*V ≤ M + g) :
    b*P + ((a-b)*2*r)*(↑(h+t+4*h) : ℤ) + 4*a*(↑(U+4*V) : ℤ) ≤
      a*(2*(↑(E+4*M) : ℤ)) + 4*a*(↑(h*(h+t+4*h)) : ℤ) := by
  have e' : (E' : ℤ) + 2*U + 2*t = E + (f:ℤ) := by exact_mod_cast e
  have m' : (M' : ℤ) + 2*V ≤ M + (g:ℤ) := by exact_mod_cast m
  push_cast at sm ⊢
  linarith only [point, mul_le_mul_of_nonneg_left sm ha.le,
    congrArg (fun z : ℤ => a*z) e', mul_le_mul_of_nonneg_left m' ha.le]

-- The private ordered-edge estimate in receipt 176238, using Mathlib's
-- Cauchy-Schwarz inequality for the last degree sum.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/reductions/Erdos151.erdos_151.variants.cliqueFree_four.R3.H2.R1.H2.R1.H1.R1.lean#L334-L400 (via LTS Wiki)
private lemma link_mantel {m : ℕ} (G : SimpleGraph (Fin m)) (N : Finset (Fin m))
    (h3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) :
    2 * (∑ a ∈ N, (N.filter (G.Adj a)).card) ≤ N.card ^ 2 := by
  let d : Fin m → ℕ := fun a => (N.filter (G.Adj a)).card
  let E : ℕ := ∑ a ∈ N, d a
  by_cases hE0 : E = 0
  · simp only [E, d] at hE0 ⊢; omega
  have hpair : ∀ a ∈ N, ∀ b ∈ N.filter (G.Adj a), d a + d b ≤ N.card := by
    intro a ha b hb
    have hbN := (mem_filter.mp hb).1
    have hab := (mem_filter.mp hb).2
    have hdisj : Disjoint (N.filter (G.Adj a)) (N.filter (G.Adj b)) := by
      rw [Finset.disjoint_left]
      intro c hca hcb
      exact h3 a ha b hbN c (mem_filter.mp hca).1 ⟨hab, (mem_filter.mp hca).2, (mem_filter.mp hcb).2⟩
    have hunion : N.filter (G.Adj a) ∪ N.filter (G.Adj b) ⊆ N :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    calc d a + d b
        = (N.filter (G.Adj a) ∪ N.filter (G.Adj b)).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ N.card := Finset.card_le_card hunion
  have hsum_pair : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b) ≤ E * N.card := by
    calc ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b)
        ≤ ∑ a ∈ N, ∑ _b ∈ N.filter (G.Adj a), N.card :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpair a ha b hb
      _ = ∑ a ∈ N, d a * N.card := by
          apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_const, smul_eq_mul]
      _ = E * N.card := by rw [← Finset.sum_mul]
  have hsum_eq : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b) = 2 * ∑ a ∈ N, d a ^ 2 := by
    have h1 : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), d a = ∑ a ∈ N, d a ^ 2 := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_const, smul_eq_mul, sq]
    have h2 : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), d b = ∑ a ∈ N, d a ^ 2 := by
      trans (∑ a ∈ N, ∑ b ∈ N, if G.Adj a b then d b else 0)
      · apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_filter]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        have hsym : (∑ a ∈ N, if G.Adj a b then d b else 0) =
            ∑ a ∈ N.filter (G.Adj b), d b := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro a _
          by_cases h : G.Adj a b
          · simp [h, h.symm]
          · have h' : ¬ G.Adj b a := fun hba => h hba.symm
            simp [h, h']
        rw [hsym, Finset.sum_const, smul_eq_mul, sq]
    simp_rw [Finset.sum_add_distrib]
    rw [h1, h2, two_mul]
  have hcs : E ^ 2 ≤ N.card * ∑ a ∈ N, d a ^ 2 := by
    simpa only [one_mul,one_pow,Finset.sum_const,smul_eq_mul,mul_one]
      using Finset.sum_mul_sq_le_sq_mul_sq N (fun _ => (1 : ℕ)) d
  have hmul : 2 * E ^ 2 ≤ N.card ^ 2 * E := by
    calc 2 * E ^ 2
        ≤ 2 * (N.card * ∑ a ∈ N, d a ^ 2) := Nat.mul_le_mul_left 2 hcs
      _ = N.card * (2 * ∑ a ∈ N, d a ^ 2) := by ring
      _ ≤ N.card * (E * N.card) := Nat.mul_le_mul_left N.card (hsum_eq ▸ hsum_pair)
      _ = N.card ^ 2 * E := by ring
  have hEpos : 0 < E := Nat.pos_of_ne_zero hE0
  exact Nat.le_of_mul_le_mul_right (by linarith [sq E] : 2 * E * E ≤ N.card ^ 2 * E) hEpos

/- The local cost and the final consequence can be varied together.
The empty-set bound and the cap-three identity start the induction.
The coefficients a and b are positive throughout. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem transfer {n : ℕ} (target : ℕ → ℕ → Prop)
    (prices : ∀ B : ℕ,
      ∃ (P : ℕ → ℕ → ℤ) (a b : ℕ → ℤ),
        (∀ s : ℕ, 0 < a s) ∧
        (∀ s : ℕ, 0 < b s) ∧
        (∀ s : ℕ, 3 ≤ s → P s 0 ≤ 0) ∧
        (∀ r : ℕ, P 3 r = 10 * (r : ℤ) * ((r : ℤ) - 9)) ∧
        (∀ s r h t f g : ℕ, 4 ≤ s → h+1 ≤ r → h+t ≤ 33 →
          (s=4 → h+t ≤ 13) → (s=5 → h+t ≤ 19) → (s=6 → h+t ≤ 26) →
          f ≤ s*h → 2*f ≤ h*h → g ≤ s*(h+t) → 2*g ≤ 2*f+t*t → g+3*h+t+1 ≤ B →
          b s * P s r + a s * (2*(f:ℤ) + 8*g) + (a s - b s) * 2*r*(5*(h:ℤ)+t) ≤
            a s * (P (s-1) (r-1-h) + 20*(h:ℤ)*h + 4*((h:ℤ)+1)*t)) ∧
        (∀ n i E M : ℕ, 258 ≤ n → 15 ≤ i → i ≤ 20 → B + 4*n ≤ 1330 →
          E + 4*M + 4*i*i ≤ 14*n + (4*B+180)*i →
          P (34-i) (n-i) ≤ 2 * (↑(E+4*M) : ℤ) →
          M + 4*n + i*i ≤ (B+43)*i →
          (∀ L β : ℤ, (∀ h t f g : ℕ, h+1 ≤ n-i → h+t ≤ 33 →
            2*f ≤ h*h → 2*g ≤ 2*f+t*t → g+3*h+t+1 ≤ B → (h+t=33 → f=0) →
            4*L + 2*((n-i:ℕ):ℤ)*((h:ℤ)+t) + 4*β*h + (2*(f:ℤ)+8*g) ≤
              P (34-i-1) (n-i-1-h) + 20*(h:ℤ)*h + 4*((h:ℤ)+1)*t) →
            ((n-i:ℕ):ℤ)*L ≤ (2*((n-i:ℕ):ℤ)-β)*M) →
          target n i)) :
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 → 258 ≤ n → G.indepNum ≤ 20 →
      (∀ v, (univ.filter (G.Adj v)).card ≤ 34) →
      (∀ v, 4*n + (univ.filter (G.Adj v)).card +
        (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤ 1330) →
      (∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) →
      (¬ cliqueTransversalNumber G ≤ n - 35) →
      15 ≤ G.indepNum ∧ target n G.indepNum := by
  let budget : ℕ := 1330 - 4*n
  let nb (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : (Fin n)) := S.filter (G.Adj v)
  let deg (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : (Fin n)) := (nb G S v).card
  let cnt (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) := ∑ x ∈ S, deg G S x

  let Apart (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
    ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

  let NoTri (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)

  let marked (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) : SimpleGraph (Fin n) := {
    Adj x y := G.Adj x y ∧ ∃ u ∈ I, G.Adj u x ∧ G.Adj u y
    symm := ⟨by
      rintro x y ⟨h,u,hu,hx,hy⟩
      exact ⟨h.symm,u,hu,hy,hx⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let MaxI (G : SimpleGraph (Fin n)) (S I : Finset (Fin n)) : Prop :=
    I ⊆ S ∧ Apart G I ∧ ∀ T ⊆ S, Apart G T → T.card ≤ I.card

  have get_nb (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n)
      (hy : y ∈ nb H S x) : y ∈ S ∧ H.Adj x y := Finset.mem_filter.mp hy
  have cost_join (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)} (h : Disjoint A B) (x : (Fin n)) :
      deg G (A ∪ B) x = deg G A x + deg G B x := by
    unfold deg nb
    rw [filter_union, card_union_of_disjoint]
    exact h.mono (filter_subset _ _) (filter_subset _ _)

  have cut_symm (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
      (∑ x ∈ A, deg G B x) = ∑ y ∈ B, deg G A y := by
    simp only [deg, nb, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    exact if_congr (G.adj_comm x y) rfl rfl

  have count_join (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)} (h : Disjoint A B) :
      cnt G (A ∪ B) = cnt G A + cnt G B + 2 * (∑ x ∈ A, deg G B x) := by
    unfold cnt
    rw [sum_union h]
    simp only [cost_join G h, sum_add_distrib]
    rw [cut_symm G B A]
    omega

  have put_nb (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n)
      (hy : y ∈ S) (e : F.Adj x y) : y ∈ nb F S x := mem_filter.mpr ⟨hy,e⟩
  have nb_sub (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
      nb F S x ⊆ S := filter_subset _ _

  have count_mono {P Q : SimpleGraph (Fin n)} (e : P ≤ Q) {A B : Finset (Fin n)} (h : A ⊆ B) :
      cnt P A ≤ cnt Q B := by
    refine le_trans (b := ∑ x ∈ A, deg Q B x) (sum_le_sum ?_)
      (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _))
    intro x _
    apply card_le_card
    intro y hy
    obtain ⟨a,b⟩ := get_nb P A x y hy
    exact mem_filter.mpr ⟨h a,e b⟩

  have count_split (M : SimpleGraph (Fin n)) (H S : Finset (Fin n)) (h : H ⊆ S) :
      cnt M (S \ H) + 2*(∑ x ∈ H, deg M S x) = cnt M S + cnt M H := by
    have dj : Disjoint H (S \ H) := disjoint_sdiff_self_right
    have eq : H ∪ (S \ H) = S := union_sdiff_of_subset h
    have c := count_join M dj
    rw [eq] at c
    have m : (∑ x ∈ H, deg M S x) = cnt M H + ∑ x ∈ H, deg M (S \ H) x := by
      unfold cnt
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      rw [← cost_join M dj,eq]
    omega
  have count_insert (G : SimpleGraph (Fin n)) {A : Finset (Fin n)} {x : (Fin n)} (hx : x ∉ A) :
      cnt G (insert x A) = cnt G A + 2 * deg G A x := by
    have h : Disjoint ({x} : Finset (Fin n)) A := disjoint_singleton_left.mpr hx
    have z : cnt G {x} = 0 := by
      unfold cnt
      rw [sum_singleton]
      simp [deg, nb]
    simpa only [singleton_union, z, zero_add, sum_singleton] using count_join G h

  have mono_tri {G : SimpleGraph (Fin n)} {D E : Finset (Fin n)} (sub : D ⊆ E) (h : NoTri G E) : NoTri G D :=
    fun _ x _ y _ z => h _ (sub x) _ (sub y) _ (sub z)
  have combine_free {G : SimpleGraph (Fin n)} {A J : Finset (Fin n)} (h : NoTri G A) (insert_apart : ∀ x ∈ J, NoTri G (insert x A))
      (indep : Apart G J) : NoTri G (A ∪ J) := by
    rintro x hx y hy z hz ⟨a,b,c⟩
    rcases mem_union.mp hx with p | p <;>
      rcases mem_union.mp hy with q | q <;> rcases mem_union.mp hz with r | r
    · exact h x p y q z r ⟨a,b,c⟩
    · exact insert_apart z r _ (mem_insert_of_mem p) _ (mem_insert_of_mem q)
        _ (mem_insert_self _ _) ⟨a,b,c⟩
    · exact insert_apart y q _ (mem_insert_of_mem p) _ (mem_insert_self _ _)
        _ (mem_insert_of_mem r) ⟨a,b,c⟩
    · exact indep _ q _ r c
    · exact insert_apart x p _ (mem_insert_self _ _) _ (mem_insert_of_mem q)
        _ (mem_insert_of_mem r) ⟨a,b,c⟩
    · exact indep _ p _ r b
    · exact indep _ p _ q a
    · exact indep _ p _ q a

  have add_free {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {x : Fin n} (free : NoTri G A)
      (hn : ∀ u ∈ A, ∀ v ∈ A, ¬ (G.Adj x u ∧ G.Adj x v ∧ G.Adj u v)) :
      NoTri G (insert x A) := by
    rintro a ha b hb c hc ⟨p,q,r⟩
    rcases mem_insert.mp ha with rfl | a <;>
      rcases mem_insert.mp hb with rfl | b <;> rcases mem_insert.mp hc with rfl | c
    · exact p.ne rfl
    · exact p.ne rfl
    · exact q.ne rfl
    · exact hn _ b _ c ⟨p,q,r⟩
    · exact r.ne rfl
    · exact hn _ a _ c ⟨p.symm,r,q⟩
    · exact hn _ a _ b ⟨q.symm,r.symm,p⟩
    · exact free _ a _ b _ c ⟨p,q,r⟩
  have two_free {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {v x : Fin n} (hx : NoTri G (insert x A))
      (hv : NoTri G (insert v A)) (good : ¬ (marked G A).Adj v x) :
      NoTri G (insert x (insert v A)) := by
    refine add_free hv ?_
    rintro a ha b hb ⟨xa,xb,ab⟩
    rcases mem_insert.mp ha with rfl | pa <;> rcases mem_insert.mp hb with rfl | pb
    · exact ab.ne rfl
    · exact good ⟨xa.symm,_,pb,ab.symm,xb.symm⟩
    · exact good ⟨xb.symm,_,pa,ab,xa.symm⟩
    · exact hx _ (mem_insert_self _ _) _ (mem_insert_of_mem pa)
        _ (mem_insert_of_mem pb) ⟨xa,xb,ab⟩
  have choose_max (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ∃ I, MaxI G S I := by
    let A := S.powerset.filter (Apart G)
    have h : A.Nonempty := ⟨∅, by simp [A, Apart]⟩
    obtain ⟨I, hi, mx⟩ := exists_max_image A Finset.card h
    obtain ⟨sub, ind⟩ := mem_filter.mp hi
    exact ⟨I, mem_powerset.mp sub, ind, fun T ht hT =>
      mx T (mem_filter.mpr ⟨mem_powerset.mpr ht, hT⟩)⟩

  have insert_apart {G : SimpleGraph (Fin n)} {I : Finset (Fin n)} {v : (Fin n)}
      (hi : Apart G I) (hn : ∀ y ∈ I, ¬ G.Adj v y) : Apart G (insert v I) := by
    intro x hx y hy e
    rcases mem_insert.mp hx with rfl | hxi
    · rcases mem_insert.mp hy with rfl | hyi
      · exact e.ne rfl
      · exact hn y hyi e
    rcases mem_insert.mp hy with rfl | hyi
    · exact hn x hxi e.symm
    · exact hi x hxi y hyi e

  have split_I {G : SimpleGraph (Fin n)} {S I : Finset (Fin n)} (h : MaxI G S I) :
      cnt G S = cnt G (S \ I) + 2 * (∑ x ∈ I, deg G S x) := by
    have hz (x) (hx : x ∈ I) : deg G I x = 0 := by
      apply Finset.card_eq_zero.mpr
      exact filter_eq_empty_iff.mpr (h.2.1 x hx)
    have dz : cnt G I = 0 := sum_eq_zero hz
    have hd : Disjoint I (S \ I) := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
    have eq : I ∪ (S \ I) = S := union_sdiff_of_subset h.1
    have q := count_join G hd
    rw [eq, dz, zero_add] at q
    rw [q]
    congr 2
    refine sum_congr rfl fun x hx => ?_
    have p := cost_join G hd x
    rw [eq, hz x hx, zero_add] at p
    exact p.symm
  /- Two vertices seeing just the same point of I must be adjacent. -/
  have exchange {G : SimpleGraph (Fin n)} {S I : Finset (Fin n)} (h : MaxI G S I)
      {j x y : (Fin n)} (hj : j ∈ I) (hx : x ∈ S \ I) (hy : y ∈ S \ I)
      (ex : nb G I x = {j}) (ey : nb G I y = {j}) (ne : x ≠ y) : G.Adj x y := by
    by_contra hn
    let J := I.erase j
    have e0 : Apart G J :=
      fun _ ha _ hb => h.2.1 _ (erase_subset _ _ ha) _ (erase_subset _ _ hb)
    have av {a : (Fin n)} (he : nb G I a = {j}) : ∀ z ∈ J, ¬ G.Adj a z := by
      intro z hz haz
      have hm : z ∈ nb G I a := mem_filter.mpr ⟨(mem_erase.mp hz).2, haz⟩
      rw [he, mem_singleton] at hm
      exact (mem_erase.mp hz).1 hm
    have e1 : Apart G (insert x (insert y J)) := by
      refine insert_apart (insert_apart e0 (av ey)) ?_
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hn
      · exact av ex z hz
    obtain ⟨xs, xi⟩ := mem_sdiff.mp hx
    obtain ⟨ys, yi⟩ := mem_sdiff.mp hy
    have sh : J ⊆ S := (erase_subset _ _).trans h.1
    have hc := h.2.2 _ (insert_subset xs (insert_subset ys sh)) e1
    have yn : y ∉ J := fun m => yi (mem_erase.mp m).2
    have xn : x ∉ insert y J := fun m => xi (mem_erase.mp ((mem_insert.mp m).resolve_left ne)).2
    rw [card_insert_of_notMem xn, card_insert_of_notMem yn, show J = I.erase j from rfl,
      card_erase_of_mem hj] at hc
    omega

  have independent_cost {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4)
      {S I : Finset (Fin n)} (h : MaxI G S I) :
      2 * S.card ≤ (∑ x ∈ I, deg G S x) + 4 * I.card := by
    let A := S \ I
    let U (j : (Fin n)) := A.filter fun x => nb G I x = {j}
    have few (j) (hj : j ∈ I) : (U j).card ≤ 2 := by
      have pair {x y : (Fin n)} (hx : x ∈ U j) (hy : y ∈ U j) (ne : x ≠ y) : G.Adj x y :=
        exchange h hj (mem_filter.mp hx).1 (mem_filter.mp hy).1
          (mem_filter.mp hx).2 (mem_filter.mp hy).2 ne
      have adjacent {x : (Fin n)} (hx : x ∈ U j) : G.Adj j x := by
        have m : j ∈ nb G I x := by rw [(mem_filter.mp hx).2]; exact mem_singleton_self j
        exact (mem_filter.mp m).2.symm
      by_contra! many
      obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp many
      have ct : G.IsNClique 3 {x,y,z} :=
        is3Clique_triple_iff.mpr ⟨pair hx hy xy, pair hx hz xz, pair hy hz yz⟩
      refine h4 (insert j {x,y,z}) (ct.insert ?_)
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact adjacent hx
      · exact adjacent hy
      · exact adjacent hz
    have one : (A.filter (fun x => deg G I x = 1)).card ≤ I.card * 2 := by
      refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul I U 2 few)
      intro x hx
      obtain ⟨ha,he⟩ := mem_filter.mp hx
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show (nb G I x).card = 1 from he)
      have m : j ∈ nb G I x := by rw [hj]; exact mem_singleton_self j
      exact mem_biUnion.mpr ⟨j, (mem_filter.mp m).1, mem_filter.mpr ⟨ha,hj⟩⟩
    have pos (x) (hx : x ∈ A) : 0 < deg G I x := by
      obtain ⟨xs,xi⟩ := mem_sdiff.mp hx
      by_contra! hn
      have e : Apart G (insert x I) := by
        refine insert_apart h.2.1 ?_
        intro z hz a
        have f : 0 < deg G I x := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,a⟩⟩
        omega
      have c := h.2.2 _ (insert_subset xs h.1) e
      rw [card_insert_of_notMem xi] at c
      omega
    have hh (x) (hx : x ∈ A) :
        2 ≤ deg G I x + (if deg G I x = 1 then (1 : ℕ) else 0) := by
      have := pos x hx
      split <;> omega
    have sm := sum_le_sum hh
    rw [sum_const, smul_eq_mul, sum_add_distrib, ← card_filter, cut_symm G A I] at sm
    have sub : A ⊆ S := sdiff_subset
    have mo : (∑ x ∈ I, deg G A x) ≤ ∑ x ∈ I, deg G S x :=
      sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ sub)
    have ca : A.card = S.card - I.card := card_sdiff_of_subset h.1
    have := card_le_card h.1
    omega

  have to_transversal (G : SimpleGraph (Fin n)) (T : Finset (Fin n))
      (ht : ∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v)
      (hf : NoTri G T) : cliqueTransversalNumber G ≤ n - T.card := by
    have h : G.IsCliqueTransversal Tᶜ := by
      intro s hs
      by_contra! miss
      have sub : s ⊆ T := fun x hx => by simpa using miss x hx
      obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp hs.2
      have cl : G.IsClique (s : Set (Fin n)) := hs.1.1
      have ab := cl ha hb ne
      obtain ⟨z, za, zb⟩ := ht a b ab
      have big : G.IsClique (↑(insert z s) : Set (Fin n)) := by
        rw [coe_insert]
        apply cl.insert
        intro x hx _
        by_cases xa : x = a
        · exact xa.symm ▸ za
        by_cases xb : x = b
        · exact xb.symm ▸ zb
        exact (hf x (sub hx) a (sub ha) b (sub hb) ⟨cl hx ha xa, cl hx hb xb, ab⟩).elim
      have mem : z ∈ s := hs.1.2 big (subset_insert z s) (mem_insert_self z s)
      exact hf z (sub mem) a (sub ha) b (sub hb) ⟨za, zb, ab⟩
    apply Nat.sInf_le
    exact ⟨Tᶜ, h, by rw [card_compl, Fintype.card_fin]⟩
  -- Charge the old marks removed with H, then the new ones inside T.
  have change_marks (G : SimpleGraph (Fin n)) (A S : Finset (Fin n)) (v : Fin n) (C : Finset (Fin n))
      (sub : C ⊆ S \ nb (marked G A) S v) :
      let M := marked G A
      let H := nb M S v
      let T := nb G S v \ H
      cnt (marked G (insert v A)) C + 2*(∑ x ∈ H, deg M S x) ≤
        cnt M S + cnt G H + cnt G T := by
    intro M H T
    have le : M ≤ G := fun _ _ e => e.1
    have ch (x) (hx : x ∈ C) (adj : G.Adj v x) : x ∈ T :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp (sub hx)).1,adj⟩,
        (mem_sdiff.mp (sub hx)).2⟩
    have step (x) (hx : x ∈ C) :
        deg (marked G (insert v A)) C x ≤
        deg M C x + if x ∈ T then deg G T x else 0 := by
      let Y := if x ∈ T then nb G T x else ∅
      have y : Y.card = if x ∈ T then deg G T x else 0 := by
        by_cases c : x ∈ T <;> simp [Y,c,deg]
      rw [← y]
      refine le_trans (b := (nb M C x ∪ Y).card) (card_le_card ?_) (card_union_le _ _)
      intro y hy
      obtain ⟨yc,e,u,hu,ux,uy⟩ := get_nb (marked G (insert v A)) C x y hy
      rcases mem_insert.mp hu with eu | uA
      · subst u
        apply mem_union_right
        rw [show Y = nb G T x from if_pos (ch x hx ux)]
        exact mem_filter.mpr ⟨ch _ yc uy,e⟩
      · apply mem_union_left
        have edge : M.Adj x y := ⟨e,u,uA,ux,uy⟩
        exact put_nb M C x y yc edge
    have sm := sum_le_sum step
    rw [sum_add_distrib,← sum_filter] at sm
    have extra : (∑ x ∈ C.filter (· ∈ T), deg G T x) ≤ cnt G T :=
      sum_le_sum_of_subset_of_nonneg (fun _ hx => (mem_filter.mp hx).2)
        (fun _ _ _ => Nat.zero_le _)
    have bd : cnt (marked G (insert v A)) C ≤ cnt M C + cnt G T :=
      sm.trans (Nat.add_le_add_left extra _)
    have l := count_mono (le_refl M) sub
    have u := count_mono le (Subset.refl H)
    have hs : H ⊆ S := nb_sub M S v
    have p := count_split M H S hs
    change cnt M C ≤ cnt M (S \ H) at l
    omega

  /- Deleting a single vertex charges both orientations of at least one edge. -/
  have avoid (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
      ∃ T ⊆ S, Apart F T ∧ 2 * S.card ≤ 2 * T.card + cnt F S := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases h : Apart F S
      · exact ⟨S,Subset.rfl,h,Nat.le_add_right _ _⟩
      unfold Apart at h
      push Not at h
      obtain ⟨x,hx,y,hy,e⟩ := h
      obtain ⟨T,ts,it,c⟩ := ih _ (erase_ssubset hx)
      have eq := count_insert F (notMem_erase x S)
      rw [insert_erase hx] at eq
      have pos : 0 < deg F (S.erase x) x :=
        card_pos.mpr ⟨y,put_nb F _ _ _ (mem_erase.mpr ⟨e.ne.symm,hy⟩) e⟩
      have := card_erase_add_one hx
      exact ⟨T,ts.trans (erase_subset _ _),it,by omega⟩

  /- The edges of a link, written on the same vertex set in every summand. -/
  have on_link (G F : SimpleGraph (Fin n)) (v : Fin n) :
      cnt F (nb G univ v) = ∑ x : Fin n, ∑ y : Fin n,
        if F.Adj x y ∧ G.Adj v x ∧ G.Adj v y then (1 : ℕ) else 0 := by
    unfold cnt deg nb
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases vx : G.Adj v x
    · rw [if_pos vx, filter_filter, card_filter]
      refine sum_congr rfl fun y _ => ?_
      exact if_congr (by simp only [vx, true_and, and_comm]) rfl rfl
    · simp [vx]

  /- If an edge is seen from m labels, its repeats cost at most 2(m−1). -/
  have overlap_pair (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) (x y : Fin n) :
      (∑ i ∈ I, if (marked G (I.erase i)).Adj x y ∧ G.Adj i x ∧ G.Adj i y
        then (1 : ℕ) else 0) + 2 * (if (marked G I).Adj x y then 1 else 0) ≤
      2 * ∑ i ∈ I, if G.Adj x y ∧ G.Adj i x ∧ G.Adj i y then 1 else 0 := by
    rw [← card_filter, ← card_filter]
    let D := I.filter fun i => (marked G (I.erase i)).Adj x y ∧ G.Adj i x ∧ G.Adj i y
    let S := I.filter fun i => G.Adj x y ∧ G.Adj i x ∧ G.Adj i y
    have ds : D ⊆ S := by
      intro i hi
      obtain ⟨a,b,c⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨a,b.1,c⟩
    have le := card_le_card ds
    change D.card + 2 * (if (marked G I).Adj x y then 1 else 0) ≤ 2 * S.card
    split
    next e =>
      obtain ⟨p,u,ui,q,r⟩ := e
      have pos : 0 < S.card := card_pos.mpr ⟨u,mem_filter.mpr ⟨ui,p,q,r⟩⟩
      rcases D.eq_empty_or_nonempty with h | ⟨i,hi⟩
      · rw [h,card_empty]; omega
      obtain ⟨_,⟨_,j,hj,a,b⟩,_⟩ := mem_filter.mp hi
      have many : 1 < S.card := one_lt_card.mpr
        ⟨j,mem_filter.mpr ⟨(mem_erase.mp hj).2,p,a,b⟩,i,ds hi,(mem_erase.mp hj).1⟩
      omega
    next => omega

  have swap_sum (I : Finset (Fin n)) (f : Fin n → Fin n → Fin n → ℕ) :
      (∑ i ∈ I, ∑ x, ∑ y, f i x y) = ∑ x, ∑ y, ∑ i ∈ I, f i x y := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm

  have overlap (G : SimpleGraph (Fin n)) (I A : Finset (Fin n)) :
      (∑ i ∈ I, cnt (marked G (I.erase i)) (nb G univ i)) + 2 * cnt (marked G I) A ≤
      2 * ∑ i ∈ I, cnt G (nb G univ i) := by
    have m := count_mono (le_refl (marked G I)) (subset_univ A)
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 m) _) ?_
    have cm : cnt (marked G I) univ =
        ∑ x, ∑ y, if (marked G I).Adj x y then (1 : ℕ) else 0 := by
      simp only [cnt, deg, nb, card_filter]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases hx : (marked G I).Adj x y <;> simp [hx]
    rw [cm]
    simp_rw [on_link]
    rw [swap_sum, swap_sum I (fun i x y =>
      if G.Adj x y ∧ G.Adj i x ∧ G.Adj i y then (1 : ℕ) else 0)]
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun y _ => ?_
    refine le_trans (le_of_eq ?_) (overlap_pair G I x y)
    apply congrArg (fun t : ℕ => t + 2 * if (marked G I).Adj x y then 1 else 0)
    refine sum_congr rfl fun i _ => ?_
    split <;> rfl

  have neighbourhood (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
      (S : Finset (Fin n)) (v : Fin n) : NoTri G (nb G S v) := by
    let L := nb G S v
    rintro x hx y hy z hz ⟨p,q,r⟩
    have t : G.IsNClique 3 {x,y,z} := is3Clique_triple_iff.mpr ⟨p,q,r⟩
    apply h4 (insert v {x,y,z}) (t.insert ?_)
    intro w hw
    have all : {x,y,z} ⊆ L := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
    exact (get_nb G S v w (all hw)).2

  have duplicate_charge (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
      (tiny : ∀ T, NoTri G T → T.card ≤ 34) (I : Finset (Fin n)) (ind : Apart G I)
      (x : Fin n) (hx : x ∈ I) :
      2 * deg G univ x + 2 * I.card ≤ 70 + cnt (marked G (I.erase x)) (nb G univ x) := by
    obtain ⟨T,ts,it,pay⟩ := avoid (marked G (I.erase x)) (nb G univ x)
    have tf := mono_tri ts (neighbourhood G h4 univ x)
    have ext (y) (hy : y ∈ I.erase x) : NoTri G (insert y T) := by
      refine add_free tf ?_
      rintro a ha b hb ⟨ya,yb,ab⟩
      exact it a ha b hb ⟨ab,y,hy,ya,yb⟩
    have sep : Disjoint T (I.erase x) := disjoint_left.mpr fun y h hy =>
      ind x hx y (mem_erase.mp hy).2 (get_nb G univ x y (ts h)).2
    have size := tiny _ (combine_free tf ext
      (fun y hy z hz => ind y (mem_erase.mp hy).2 z (mem_erase.mp hz).2))
    rw [card_union_of_disjoint sep] at size
    have := card_erase_add_one hx
    change 2 * (nb G univ x).card + _ ≤ _
    omega

  /- Upper bound for the weighted edge count at a maximum independent set.
  The overlap inequality charges every repeated mark before using the link budgets. -/
  have upper (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
      (hd : ∀ v, deg G univ v ≤ 34)
      (link : ∀ v, deg G univ v + cnt G (nb G univ v) ≤ budget)
      (tiny : ∀ T, NoTri G T → T.card ≤ 34) (I : Finset (Fin n)) (hi : MaxI G univ I) :
      cnt G (univ \ I) + 4 * cnt (marked G I) (univ \ I) + 4 * I.card * I.card ≤
        14 * n + (4*budget+180) * I.card ∧
      cnt (marked G I) (univ \ I) + 4*n + I.card*I.card ≤ (budget+43) * I.card := by
    have charge := sum_le_sum (s := I) (duplicate_charge G h4 tiny I hi.2.1)
    rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul,
        sum_add_distrib, sum_const, smul_eq_mul] at charge
    have both := overlap G I (univ \ I)
    have links := sum_le_sum (s := I) (fun x _ => link x)
    rw [sum_add_distrib, sum_const, smul_eq_mul] at links
    have total : cnt G univ ≤ n*34 := by
      simpa only [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] using
        sum_le_sum (s := univ) (fun x _ => hd x)
    have cross := independent_cost h4 hi
    rw [card_univ, Fintype.card_fin] at cross
    have part := split_I hi
    constructor <;> linarith only [charge, both, links, total, cross, part]

  /- Each old degree appears once per marked neighbour in the deletion sum. -/
  have reindex (M : SimpleGraph (Fin n)) (S : Finset (Fin n)) (w : Fin n → ℕ) :
      (∑ v ∈ S, ∑ x ∈ nb M S v, w x) = ∑ x ∈ S, deg M S x * w x := by
    unfold nb
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    have eq (v) : (if M.Adj v x then w x else 0) =
        (if M.Adj x v then w x else 0) := if_congr (M.adj_comm v x) rfl rfl
    simp_rw [eq]
    rw [← sum_filter, sum_const, smul_eq_mul]

  have lost_edges (G M : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n)
      (hv : v ∈ S) :
      let H := nb M S v
      let T := nb G S v \ H
      cnt G ((S \ H).erase v) + 2 * (∑ x ∈ H, deg G S x) + 2 * T.card =
        cnt G S + cnt G H := by
    intro H T
    have hv' : v ∈ S \ H := mem_sdiff.mpr ⟨hv,fun e => (get_nb M S v v e).2.ne rfl⟩
    have adj : nb G ((S \ H).erase v) v = T := by
      ext x
      simp only [nb, T, mem_filter, mem_erase, mem_sdiff]
      exact ⟨fun ⟨⟨_,a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨⟨c.ne.symm,a,b⟩,c⟩⟩
    have e := count_insert G (notMem_erase v (S \ H))
    rw [insert_erase hv'] at e
    unfold deg at e
    rw [adj] at e
    have d := count_split G H S (nb_sub M S v)
    omega

  /- The two counts of the weighted degrees in the marked neighbourhoods
  cancel. The extra term with coefficient a−b cancels against the total weight. -/
  have average (M : SimpleGraph (Fin n)) (S : Finset (Fin n)) (w : Fin n → ℕ)
      (ns : S.Nonempty) (P a b : ℤ) (bp : 0 < b)
      (one : ∀ v ∈ S, b * P + ((a-b)*2*S.card)*(w v) +
          4*a*(↑(∑ x ∈ nb M S v, w x) : ℤ) ≤
        a*(2*(↑(∑ x ∈ S, w x) : ℤ)) + 4*a*(↑(deg M S v * w v) : ℤ)) :
      P ≤ 2*(↑(∑ x ∈ S, w x) : ℤ) := by
    have q := sum_le_sum one
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
        ← mul_sum, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul,
        ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, reindex] at q
    have pos : (0 : ℤ) < S.card := by exact_mod_cast card_pos.mpr ns
    apply le_of_mul_le_mul_left _ (mul_pos pos bp)
    linarith only [q]

  /- A is already chosen. S consists of candidates for the next point.
  Every candidate still has a neighbour in the original independent set. -/
  let Ready (G : SimpleGraph (Fin n)) (A S : Finset (Fin n)) (s : ℕ) : Prop :=
    Disjoint A S ∧ NoTri G A ∧ (∀ v ∈ S, NoTri G (insert v A)) ∧
      (∀ v ∈ S, ∃ w ∈ A, G.Adj v w) ∧ A.card + s = 34

  have initial (G : SimpleGraph (Fin n)) (I : Finset (Fin n))
      (hi : MaxI G univ I) (m : I.card ≤ 34) :
      Ready G I (univ \ I) (34-I.card) := by
    have no : NoTri G I := by
      rintro x hx y hy z hz ⟨e,_⟩
      exact hi.2.1 x hx y hy e
    refine ⟨disjoint_sdiff_self_right,no,?_,?_,Nat.add_sub_of_le m⟩
    · intro v _
      refine add_free no ?_
      rintro x hx y hy ⟨_,_,e⟩
      exact hi.2.1 x hx y hy e
    · intro v hv
      by_contra! h
      have mx := hi.2.2 _ (subset_univ _) (insert_apart hi.2.1 h)
      rw [card_insert_of_notMem (mem_sdiff.mp hv).2] at mx
      omega

  have card_eq (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) (hi : MaxI G univ I) :
      I.card = G.indepNum := by
    refine G.maximumIndepSet_card_eq_indepNum I ⟨?_,?_⟩
    · intro x hx y hy _
      exact hi.2.1 x hx y hy
    · intro J hj
      refine hi.2.2 J (subset_univ _) ?_
      intro x hx y hy e
      exact hj hx hy e.ne e

  have cap {G : SimpleGraph (Fin n)} {s : ℕ} {A S : Finset (Fin n)}
      (tiny : ∀ T, NoTri G T → T.card ≤ 34) (q : Ready G A S s) :
      ∀ J ⊆ S, Apart G J → J.card ≤ s := by
    obtain ⟨ds,fa,ext,_,size⟩ := q
    intro J hjs ij
    have sm := tiny _ (combine_free fa (fun x hx => ext x (hjs hx)) ij)
    rw [card_union_of_disjoint (ds.mono_right hjs)] at sm
    omega

  have child {G : SimpleGraph (Fin n)} {s : ℕ} {A S : Finset (Fin n)}
      (q : Ready G A S (s+1)) {v : Fin n} (hv : v ∈ S) :
      let H := nb (marked G A) S v
      let C := (S \ H).erase v
      Ready G (insert v A) C s ∧ C.card + 1 + H.card = S.card := by
    intro H C
    let M := marked G A
    obtain ⟨ds,_,ext,out,size⟩ := q
    have sub : C ⊆ S \ H := erase_subset _ _
    have mv : v ∉ A := fun e => Finset.disjoint_left.mp ds e hv
    refine ⟨⟨?_,ext v hv,?_,?_,?_⟩,?_⟩
    · apply Finset.disjoint_left.mpr
      intro x hx cx
      rcases mem_insert.mp hx with e | ax
      · exact (mem_erase.mp cx).1 e
      · exact Finset.disjoint_left.mp ds ax (mem_sdiff.mp (sub cx)).1
    · intro x hx
      obtain ⟨xs,hn⟩ := mem_sdiff.mp (sub hx)
      exact two_free (ext x xs) (ext v hv) (fun e => hn (put_nb M S v x xs e))
    · intro x hx
      obtain ⟨w,hw,e⟩ := out x (mem_sdiff.mp (sub hx)).1
      exact ⟨w,mem_insert_of_mem hw,e⟩
    · rw [card_insert_of_notMem mv]; omega
    · have hv' : v ∈ S \ H := mem_sdiff.mpr ⟨hv,fun e => (get_nb M S v v e).2.ne rfl⟩
      rw [show C.card+1 = (S \ H).card from card_erase_add_one hv']
      exact card_sdiff_add_card_eq_card (nb_sub M S v)

  -- Adapt small_link using the sharper base case R(3,4) ≤ 9.
  have link_order (G : SimpleGraph (Fin n))
      (ramsey : ∀ N : Finset (Fin n), NoTri G N →
        (∀ J ⊆ N, Apart G J → J.card ≤ 3) → N.card ≤ 8) (s : ℕ) :
      ∀ N : Finset (Fin n), NoTri G N →
        (∀ J ⊆ N, Apart G J → J.card ≤ s) → 3 ≤ s →
        2 * N.card + 2 ≤ s * (s+3) := by
    induction s with
    | zero => intro N tri cap hs; omega
    | succ s ih =>
      intro N tri cap hs
      by_cases first : s = 2
      · subst s
        have b := ramsey N tri cap
        omega
      have lim : 3 ≤ s := by omega
      rcases N.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
      · rw [card_empty]
        nlinarith
      let D := nb G N v
      let B := (N.erase v) \ D
      have sub : B ⊆ N := sdiff_subset.trans (erase_subset _ _)
      have outside (x) (hx : x ∈ B) : x ≠ v ∧ ¬ G.Adj v x := by
        obtain ⟨a,b⟩ := mem_sdiff.mp hx
        exact ⟨(mem_erase.mp a).1,fun h => b (put_nb G N v x (sub hx) h)⟩
      have a : D.card ≤ s+1 := by
        apply cap _ (nb_sub G N v)
        intro x hx y hy e
        obtain ⟨p,q⟩ := get_nb G N v x hx
        obtain ⟨r,t⟩ := get_nb G N v y hy
        exact tri v hv x p y r ⟨q,t,e⟩
      have nextCap : ∀ J ⊆ B, Apart G J → J.card ≤ s := by
        intro J hj ind
        have ind' : Apart G (insert v J) :=
          insert_apart ind (fun x hx => (outside x (hj hx)).2)
        have f := cap (insert v J) (insert_subset hv (hj.trans sub)) ind'
        have hvj : v ∉ J := fun j => (outside v (hj j)).1 rfl
        rw [card_insert_of_notMem hvj] at f
        omega
      have b := ih B (mono_tri sub tri) nextCap lim
      have inc : D ⊆ N.erase v := by
        intro x hx
        obtain ⟨p,q⟩ := get_nb G N v x hx
        exact mem_erase.mpr ⟨q.ne.symm,p⟩
      have c : B.card + D.card = (N.erase v).card := card_sdiff_add_card_eq_card inc
      have e := card_erase_add_one hv
      nlinarith only [a,b,c,e]
  -- In local_budget one outside neighbour now pays one unit of degree
  -- in addition to the edge to an outside witness for every marked neighbour.
  have local_bounds (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
      (ramsey : ∀ N : Finset (Fin n), NoTri G N →
        (∀ J ⊆ N, Apart G J → J.card ≤ 3) → N.card ≤ 8)
      (hd : ∀ v, deg G univ v ≤ 34)
      (link : ∀ v, deg G univ v + cnt G (nb G univ v) ≤ budget)
      (s : ℕ) (hs : 4 ≤ s) (A S : Finset (Fin n)) (ds : Disjoint A S)
      (v : Fin n) (out : ∃ w ∈ A, G.Adj v w)
      (cap : ∀ J ⊆ S, Apart G J → J.card ≤ s) :
      let H := nb (marked G A) S v
      let T := nb G S v \ H
      let h := H.card
      let t := T.card
      let f := cnt G H
      let g := cnt G H + cnt G T
      h+t ≤ 33 ∧ (s=4 → h+t ≤ 13) ∧ (s=5 → h+t ≤ 19) ∧ (s=6 → h+t ≤ 26) ∧
        f ≤ s*h ∧ 2*f ≤ h*h ∧ g ≤ s*(h+t) ∧ 2*g ≤ 2*f+t*t ∧ g+3*h+t+1 ≤ budget ∧
      (h+t=33 → f=0) := by
    intro H T h t f g
    let L := nb G S v
    let U := nb G univ v
    let O := U \ L
    have sub : H ⊆ L := by
      intro x hx
      obtain ⟨xs,e,_⟩ := get_nb (marked G A) S v x hx
      exact put_nb G S v x xs e
    have tl : T ⊆ L := sdiff_subset
    have ls : L ⊆ S := nb_sub G S v
    have lu : L ⊆ U := filter_subset_filter _ (subset_univ _)
    have cl : h+t = L.card := by
      rw [Nat.add_comm]
      exact card_sdiff_add_card_eq_card sub
    have extra : L.card + 1 ≤ U.card := by
      obtain ⟨w,wa,vw⟩ := out
      have wout : w ∉ L := fun hw => Finset.disjoint_left.mp ds wa (ls hw)
      rw [← card_insert_of_notMem wout]
      exact card_le_card (insert_subset (put_nb G univ v w (mem_univ w) vw) lu)
    have gl := count_join G (show Disjoint L O from disjoint_sdiff_self_right)
    rw [show L ∪ O = U from union_sdiff_of_subset lu] at gl
    have gc := count_join G (show Disjoint H T from disjoint_sdiff_self_right)
    rw [show H ∪ T = L from union_sdiff_of_subset sub] at gc
    have at_least (x) (hx : x ∈ H) : 1 ≤ deg G O x := by
      obtain ⟨_,_,y,ya,vy,yx⟩ := get_nb (marked G A) S v x hx
      have yout : y ∉ L := fun yl => Finset.disjoint_left.mp ds ya (ls yl)
      have yo : y ∈ O := mem_sdiff.mpr ⟨put_nb G univ v y (mem_univ y) vy.symm,yout⟩
      exact card_pos.mpr ⟨y,put_nb G O x y yo yx.symm⟩
    have pay : h ≤ ∑ x ∈ L, deg G O x := by
      have sm := sum_le_sum at_least
      rw [sum_const,smul_eq_mul,mul_one] at sm
      exact sm.trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
    have limD : U.card ≤ 34 := hd v
    have limU : U.card + cnt G U ≤ budget := link v
    have limG : g ≤ cnt G L := by
      rw [gc]
      exact Nat.le_add_right _ _
    have paid : g + 3*h + t + 1 ≤ budget := by omega
    have tri : NoTri G L := by
      rintro x hx y hy z hz ⟨p,q,r⟩
      have c : G.IsNClique 3 {x,y,z} := is3Clique_triple_iff.mpr ⟨p,q,r⟩
      apply h4 (insert v {x,y,z}) (c.insert ?_)
      intro w hw
      have all : {x,y,z} ⊆ L := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
      exact (get_nb G S v w (all hw)).2
    have capL : ∀ J ⊆ L, Apart G J → J.card ≤ s :=
      fun J hj => cap J (hj.trans ls)
    have capH : ∀ J ⊆ H, Apart G J → J.card ≤ s :=
      fun J hj => capL J (hj.trans sub)
    have ord := link_order G ramsey s L tri capL (by omega)
    have lh : f ≤ s*h := by
      rw [Nat.mul_comm s h]
      exact (small_link G s H (mono_tri sub tri) capH).2
    have lg : g ≤ s*(h+t) := by
      rw [cl,Nat.mul_comm]
      exact limG.trans (small_link G s L tri capL).2
    have mh : 2*f ≤ h*h := by
      rw [← sq]
      exact link_mantel G H (mono_tri sub tri)
    have mt : 2*cnt G T ≤ t*t := by
      rw [← sq]
      exact link_mantel G T (mono_tri tl tri)
    -- At residual degree 33 there is just one outside neighbour of v.
    -- Every marked neighbour sees that same point. Their independence
    -- follows by excluding a triangle in the entire link of v.
    have cramped (e : h+t=33) : f=0 := by
      have one : O.card ≤ 1 := by
        have sz : O.card + L.card = U.card := card_sdiff_add_card_eq_card lu
        omega
      have free : NoTri G U := neighbourhood G h4 univ v
      apply sum_eq_zero
      intro x hx
      apply card_eq_zero.mpr
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro y hy
      obtain ⟨yh,xy⟩ := get_nb G H x y hy
      obtain ⟨a,ha⟩ := card_pos.mp (at_least x hx)
      obtain ⟨b,hb⟩ := card_pos.mp (at_least y yh)
      obtain ⟨ao,xa⟩ := get_nb G O x a ha
      obtain ⟨bo,yb⟩ := get_nb G O y b hb
      have ab := card_le_one.mp one a ao b bo
      subst b
      exact free x (lu (sub hx)) y (lu (sub yh)) a (mem_sdiff.mp ao).1 ⟨xy,xa,yb⟩
    refine ⟨by omega,?_,?_,?_,lh,mh,lg,?_,paid,cramped⟩
    · intro e; rw [e] at ord; omega
    · intro e; rw [e] at ord; omega
    · intro e; rw [e] at ord; omega
    · change 2*(f + cnt G T) ≤ 2*f + t*t
      omega

  let wt (G M : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :=
    deg G S v + 4 * deg M S v

  have total_wt (G M : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
      (∑ v ∈ S, wt G M S v) = cnt G S + 4 * cnt M S := by
    simp only [wt, cnt, sum_add_distrib, mul_sum]

  have split_neighbours (G : SimpleGraph (Fin n)) (A S : Finset (Fin n)) (v : Fin n) :
      let H := nb (marked G A) S v
      let T := nb G S v \ H
      deg G S v = H.card + T.card := by
    intro H T
    have sub : H ⊆ nb G S v := by
      intro x hx
      obtain ⟨xs,e,_⟩ := get_nb (marked G A) S v x hx
      exact mem_filter.mpr ⟨xs,e⟩
    rw [Nat.add_comm]
    exact (card_sdiff_add_card_eq_card sub).symm

  obtain ⟨P,a,b,a_pos,b_pos,empty,base_eq,step,root⟩ := prices budget
  /- At cap three, a single deletion leaves at most eight vertices. -/
  have floor_three (G : SimpleGraph (Fin n))
      (small : ∀ N : Finset (Fin n), (∀ J ⊆ N, Apart G J → J.card ≤ 2) → N.card ≤ 8)
      (tiny : ∀ T, NoTri G T → T.card ≤ 34)
      (A S : Finset (Fin n)) (q : Ready G A S 3) :
      P 3 S.card ≤ 2*(↑(cnt G S + 4 * cnt (marked G A) S) : ℤ) := by
    have lb (v) (hv : v ∈ S) : 5 * S.card ≤ wt G (marked G A) S v + 45 := by
      obtain ⟨hc,eq⟩ := child (s := 2) q hv
      have c := small _ (cap tiny hc)
      have sz := split_neighbours G A S v
      unfold wt
      change 5 * S.card ≤ deg G S v + 4 * (nb (marked G A) S v).card + 45
      omega
    have sm := sum_le_sum lb
    rw [sum_const,smul_eq_mul,sum_add_distrib,total_wt,sum_const,smul_eq_mul] at sm
    rw [base_eq]
    zify at sm
    push_cast
    linarith only [sm]

  /- Average the inequalities after deleting one vertex and its marked neighbours.
  The old marks on the remaining graph persist. A new mark has both ends in T. -/
  have lower (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
      (hd : ∀ v, deg G univ v ≤ 34)
      (link : ∀ v, deg G univ v + cnt G (nb G univ v) ≤ budget)
      (tiny : ∀ T, NoTri G T → T.card ≤ 34)
      (s : ℕ) (hs : 3 ≤ s) (A S : Finset (Fin n)) (q : Ready G A S s) :
      P s S.card ≤ 2 * (↑(cnt G S + 4 * cnt (marked G A) S) : ℤ) := by
    induction s, hs using Nat.le_induction generalizing A S with
    | base => exact floor_three G (Alpha35.small G h4) tiny A S q
    | succ s hs ih =>
      rcases S.eq_empty_or_nonempty with rfl | ns
      · simpa only [card_empty, cnt, sum_empty, mul_zero, add_zero, Nat.cast_zero] using
          empty (s+1) (by omega)
      let M := marked G A
      rw [← total_wt]
      apply average M S (wt G M S) ns _ (a (s+1)) (b (s+1)) (b_pos _)
      intro v hv
      let H := nb M S v
      let T := nb G S v \ H
      let C := (S \ H).erase v
      have ch : Ready G (insert v A) C s ∧ C.card + 1 + H.card = S.card := child q hv
      have cost := ih (insert v A) C ch.1
      have eq := ch.2
      have size : S.card - 1 - H.card = C.card := by omega
      have room : H.card + 1 ≤ S.card := by omega
      have ss : 4 ≤ s+1 := by omega
      obtain ⟨d,d4,d5,d6,f1,f2,g1,g2,g3,_⟩ :=
        local_bounds G h4 (Alpha35.ramsey G) hd link (s+1) ss A S q.1 v
          (q.2.2.2.1 v hv) (cap tiny q)
      have price := step (s+1) S.card H.card T.card (cnt G H) (cnt G H + cnt G T)
        ss room d d4 d5 d6 f1 f2 g1 g2 g3
      rw [Nat.add_sub_cancel, size] at price
      have m : cnt (marked G (insert v A)) C + 2*(∑ x ∈ H, deg M S x) ≤
          cnt M S + (cnt G H + cnt G T) := by
        rw [← Nat.add_assoc]
        exact change_marks G A S v C (erase_subset _ _)
      have e : cnt G C + 2*(∑ x ∈ H, deg G S x) + 2*T.card = cnt G S + cnt G H :=
        lost_edges G M S v hv
      have localSum : (∑ x ∈ H, wt G M S x) =
          (∑ x ∈ H, deg G S x) + 4 * ∑ x ∈ H, deg M S x := by
        simp only [wt, sum_add_distrib, mul_sum]
      have val : wt G M S v = H.card + T.card + 4 * H.card := by
        unfold wt
        rw [split_neighbours G A S v]
      rw [total_wt, val, localSum]
      exact child_cost _ _ _ _ (a_pos _) _ _ _ _ _ _ _ _ _ _ _ price cost e m

  /- Use a second averaging inequality at the initial state. The
  normal induction charges one price to both kinds of degree. In
  this last step the price β on a marked incidence is independent. -/
  have last_step (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
      (hd : ∀ v, deg G univ v ≤ 34)
      (link : ∀ v, deg G univ v + cnt G (nb G univ v) ≤ budget)
      (tiny : ∀ T, NoTri G T → T.card ≤ 34)
      (s : ℕ) (hs : 4 ≤ s) (A S : Finset (Fin n)) (q : Ready G A S s)
      (L β : ℤ)
      (price : ∀ h t f g : ℕ, h+1 ≤ S.card → h+t ≤ 33 →
        2*f ≤ h*h → 2*g ≤ 2*f+t*t → g+3*h+t+1 ≤ budget → (h+t=33 → f=0) →
        4*L + 2*(S.card:ℤ)*((h:ℤ)+t) + 4*β*h + (2*(f:ℤ)+8*g) ≤
          P (s-1) (S.card-1-h) + 20*(h:ℤ)*h + 4*((h:ℤ)+1)*t) :
      (S.card:ℤ)*L ≤ (2*(S.card:ℤ)-β)*cnt (marked G A) S := by
    let M := marked G A
    have one (v) (hv : v ∈ S) :
        4*L + 2*(S.card:ℤ)*(deg G S v) + 4*β*(deg M S v) +
          4*(↑(∑ x ∈ nb M S v, wt G M S x) : ℤ) ≤
          2*(↑(cnt G S+4*cnt M S) : ℤ) + 4*(↑(deg M S v * wt G M S v) : ℤ) := by
      let H := nb M S v
      let T := nb G S v \ H
      let C := (S \ H).erase v
      have ch : Ready G (insert v A) C (s-1) ∧ C.card + 1 + H.card = S.card := by
        have sc : s-1+1=s := by omega
        exact child (s := s-1) (sc.symm ▸ q) hv
      have cost := lower G h4 hd link tiny (s-1) (by omega) (insert v A) C ch.1
      have eq := ch.2
      have size : S.card - 1 - H.card = C.card := by omega
      obtain ⟨d,_,_,_,_,f2,_,g2,g3,free⟩ :=
        local_bounds G h4 (Alpha35.ramsey G) hd link s hs A S q.1 v
          (q.2.2.2.1 v hv) (cap tiny q)
      have pt := price H.card T.card (cnt G H) (cnt G H + cnt G T)
        (by omega) d f2 g2 g3 free
      rw [size] at pt
      have m : cnt (marked G (insert v A)) C + 2*(∑ x ∈ H, deg M S x) ≤
          cnt M S + (cnt G H + cnt G T) := by
        rw [← Nat.add_assoc]
        exact change_marks G A S v C (erase_subset _ _)
      have e : cnt G C + 2*(∑ x ∈ H, deg G S x) + 2*T.card = cnt G S + cnt G H :=
        lost_edges G M S v hv
      have localSum : (∑ x ∈ H, wt G M S x) =
          (∑ x ∈ H, deg G S x) + 4 * ∑ x ∈ H, deg M S x := by
        simp only [wt, sum_add_distrib, mul_sum]
      have val : wt G M S v = H.card + T.card + 4 * H.card := by
        unfold wt
        rw [split_neighbours G A S v]
      rw [val, localSum, split_neighbours G A S v]
      exact end_cost L β _ _ _ _ _ _ _ _ _ _ _ _ pt cost e m
    have total := sum_le_sum one
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
        sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum, ← mul_sum,
        sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
        ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum,
        reindex] at total
    change (S.card:ℤ)*L ≤ (2*(S.card:ℤ)-β)*cnt M S
    unfold cnt at total ⊢
    push_cast at total ⊢
    linarith only [total]

  intro G h4 hn hi20 hd link ht hbad
  have bl : budget + 4*n ≤ 1330 := by
    have hx := link ⟨0, by omega⟩
    unfold budget
    omega
  have capB : budget ≤ 298 := by omega
  have lk (v) : deg G univ v + cnt G (nb G univ v) ≤ budget := by
    have e : 4*n + deg G univ v + cnt G (nb G univ v) ≤ 1330 := link v
    unfold budget
    omega
  have lb := Alpha35.large G h4 hn hd (fun v => (lk v).trans capB)
  have tiny (T) (hT : NoTri G T) : T.card ≤ 34 := by
    have := to_transversal G T ht hT
    omega
  obtain ⟨I, hi⟩ := choose_max G univ
  have sz := card_eq G I hi
  have i15 : 15 ≤ I.card := sz.symm ▸ lb
  have i20 : I.card ≤ 20 := sz.symm ▸ hi20
  have up := upper G h4 hd lk tiny I hi
  have pay := lower G h4 hd lk tiny (34-I.card) (by omega) I (univ \ I)
      (initial G I hi (by omega))
  have t : (univ \ I).card = n - I.card := by
    rw [card_sdiff_of_subset hi.1, card_univ, Fintype.card_fin]
  rw [t] at pay
  have last := last_step G h4 hd lk tiny (34-I.card) (by omega) I (univ \ I)
      (initial G I hi (by omega))
  rw [t] at last
  have out := root n I.card _ _ hn i15 i20 bl up.1 pay up.2 last
  rw [sz] at out
  exact ⟨lb, out⟩

/-- The remaining orders and independence numbers when the graph
    has no clique transversal of size at most n − 35. -/
theorem residual {n : ℕ}
    (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4) (hn : 258 ≤ n)
    (hi20 : G.indepNum ≤ 20)
    (hd : ∀ v, (univ.filter (G.Adj v)).card ≤ 34)
    (link : ∀ v, 4*n + (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤ 1330)
    (ht : ∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v)
    (hbad : ¬ cliqueTransversalNumber G ≤ n - 35) :
    15 ≤ G.indepNum ∧ n ≤ 262 ∧
      332*n + 358*G.indepNum + 2*G.indepNum*G.indepNum ≤ 93072 :=
  transfer (fun r i => r ≤ 262 ∧ 332*r + 358*i + 2*i*i ≤ 93072)
    Cost35.bounds G h4 hn hi20 hd link ht hbad

end Mark35

namespace Mark35

-- The second potential and the independent price on marked edges
-- exclude the two pairs on the boundary n + 2i = 293.
theorem residualBoth {n : ℕ}
    (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4) (hn : 258 ≤ n)
    (hi20 : G.indepNum ≤ 20)
    (hd : ∀ v, (univ.filter (G.Adj v)).card ≤ 34)
    (link : ∀ v, 4*n + (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤ 1330)
    (ht : ∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v)
    (hbad : ¬ cliqueTransversalNumber G ≤ n - 35) :
    15 ≤ G.indepNum ∧ n ≤ 262 ∧ n + 2*G.indepNum ≤ 292 := by
  obtain ⟨lo,up,_⟩ := residual G h4 hn hi20 hd link ht hbad
  obtain ⟨_,q,ex1,ex2⟩ := transfer
    (fun r i => 120*r + 8*r*i + 2*i*i ≤ 38624 + 1673*i ∧
      ¬(r=259 ∧ i=17) ∧ ¬(r=261 ∧ i=16))
    Cost35.bounds127 G h4 hn hi20 hd link ht hbad
  have cut : n + 2*G.indepNum ≤ 293 := by
    by_contra! big
    have nn : (294:ℤ) ≤ (n:ℤ) + 2*(G.indepNum:ℤ) := by omega
    have x := mul_nonneg (show 0 ≤ (n:ℤ)-258 by omega)
      (show 0 ≤ 16*(G.indepNum:ℤ)-223 by omega)
    zify at q
    linarith only [q, nn, x, sq_nonneg ((G.indepNum:ℤ)-18)]
  exact ⟨lo,up,by omega⟩

end Mark35

def H1 : Prop :=
  ∀ n k : ℕ, Erdos151.H n = k → k = 35 → 259 ≤ n → n ≤ 262 →
    (∀ q s u v : ℕ, 30 + 8*q + 7*s + 2*u + v < k →
      225 + 75*q + 60*s + 15*u + 6*v < n) →
    ∀ G : SimpleGraph (Fin n), let i := G.indepNum
    (15 ≤ i ∧ n + 2*i ≤ 292) →
    (i ≤ k - 1 ∧ 2*n ≤ i * (k+3) ∧
      ∀ l : ℕ, (8*l+6)*n + 4*l*(l+3)*i + 4*n*i ≤
        n*(k-1) + (k*k + 3*k + 12)*i + 8*l*i + 4*l*(l+3)*(k-1)) →
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < k) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = k → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * (k - 1) + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) →
    (4 * n ≤ k * k + k + 2) →
    (∀ v, 4 * n + (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
        k * k + 3 * k) →
    (4 * n * n + (∑ v : Fin n, (univ.filter (G.Adj v)).card * (k - (univ.filter (G.Adj v)).card)) +
      6 * (G.cliqueFinset 3).card ≤ n * (k * k + 3 * k)) →
    (4 * n * n + 6 * (G.cliqueFinset 3).card ≤ n * (k + 1) * (k + 1)) →
    ((13 * k + 27) * (n - 1) * (n - 2) +
      4 * n * ((2 * k) * (2 * k - 1) * (2 * k - 2)) ≤
        (k + 1) * (k + 1) *
          ((2 * k) * (2 * k - 1) * (2 * k - 2))) →
    ((n : ℝ) * ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + 1) ≤
      (k : ℝ) * ((k : ℝ) - 1) ^ 2) →
    cliqueTransversalNumber G ≤ n - k

def H2 : Prop :=
  ∀ n k : ℕ, Erdos151.H n = k → 36 ≤ k → 269 ≤ n →
    (∀ q s u v : ℕ, 30 + 8*q + 7*s + 2*u + v < k →
      225 + 75*q + 60*s + 15*u + 6*v < n) →
    (∀ q s u v : ℕ, 34 + 8*q + 7*s + 2*u + v < k →
      258 + 75*q + 60*s + 15*u + 6*v < n) →
    (∀ q s u v : ℕ, 35 + 8*q + 7*s + 2*u + v < k →
      268 + 75*q + 60*s + 15*u + 6*v < n) →
    ∀ G : SimpleGraph (Fin n), let i := G.indepNum
    (i ≤ k - 1 ∧ 2*n ≤ i * (k+3) ∧
      ∀ l : ℕ, (8*l+6)*n + 4*l*(l+3)*i + 4*n*i ≤
        n*(k-1) + (k*k + 3*k + 12)*i + 8*l*i + 4*l*(l+3)*(k-1)) →
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < k) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = k → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * (k - 1) + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) →
    (4 * n ≤ k * k + k + 2) →
    (∀ v, 4 * n + (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
        k * k + 3 * k) →
    (4 * n * n + (∑ v : Fin n, (univ.filter (G.Adj v)).card * (k - (univ.filter (G.Adj v)).card)) +
      6 * (G.cliqueFinset 3).card ≤ n * (k * k + 3 * k)) →
    (4 * n * n + 6 * (G.cliqueFinset 3).card ≤ n * (k + 1) * (k + 1)) →
    ((13 * k + 27) * (n - 1) * (n - 2) +
      4 * n * ((2 * k) * (2 * k - 1) * (2 * k - 2)) ≤
        (k + 1) * (k + 1) *
          ((2 * k) * (2 * k - 1) * (2 * k - 2))) →
    ((n : ℝ) * ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + 1) ≤
      (k : ℝ) * ((k : ℝ) - 1) ^ 2) →
    cliqueTransversalNumber G ≤ n - k

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 n k hk lo ord
  have u := order_cut258 (n := n) (k := k) (le_of_eq hk.symm)
  have v := order_cut268 (n := n) (k := k) (le_of_eq hk.symm)
  by_cases small : k = 35
  · rw [small] at hk ord u ⊢
    intro G
    dsimp only
    intro ic h4 hd book cover nor nor' tri quad link glob glob' poly lg
    have hn : 259 ≤ n := u 0 0 0 0 (by decide)
    have i20 : G.indepNum ≤ 20 := by
      have f := ic.2.2 16
      rw [Nat.mul_assoc 4 n G.indepNum] at f
      have g := Nat.mul_le_mul_right G.indepNum hn
      omega
    by_contra bad
    obtain ⟨low,up,sloped⟩ := Mark35.residualBoth G h4 (by omega) i20
      (fun x => Nat.le_of_lt_succ (hd x)) link cover bad
    exact bad (h1 n 35 hk rfl hn up ord G ⟨low,sloped⟩ ic h4 hd book cover nor nor'
      tri quad link glob glob' poly lg)
  have hi : 36 ≤ k := by omega
  have n269 : 269 ≤ n := v 0 0 0 0 (by omega)
  exact h2 n k hk hi n269 ord u v

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

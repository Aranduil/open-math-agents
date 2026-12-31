import OMAReductions.R_sync_rank_conjecture_R2_H2_R1_H2_R1
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Field.Rat

-- Reduction sync-rank-conjecture.R2.H2.R1.H2.R1.H2.R1 of step sync-rank-conjecture.R2.H2.R1.H2.R1.H2
-- Credit: @winsid96

/-!
# Completing one kernel class at a time

For the rank conjecture see https://arxiv.org/abs/2511.09703 §2.1.
The overlapping case is from #400055. We use the fixed kernel condition
of stable_kernel_rank_bound (LTS Wiki 4191152) and adapt the suffix
argument of #398470.

Suppose m identifies every pair that can be merged. Assume that on any
word fiber, a letter decreasing preimage size implies the existence of
a letter increasing it. A largest class stays full under any prefix,
and strong connectivity then forces every class to have the same size b.

We center each proper suffix vector on its own class. The r independent
zero sum constraints save r coordinates, so a shortest size change costs
at most n-r letters. If this shortest change is a decrease, replace its
first letter to get growth. Completing all r classes costs at most
r(b-1)(n-r) = (n-r)² letters.
-/

namespace OMA.R_sync_rank_conjecture_R2_H2_R1_H2_R1_H2_R1
open OMA.S_sync_rank_conjecture Finset
open scoped symmDiff

variable {n k : ℕ}

private lemma act_append (δ : Aut n k) (u v : List (Fin k)) (p : Fin n) :
    act δ (u ++ v) p = act δ v (act δ u p) := List.foldl_append

private lemma pull (δ : Aut n k) (q : Fin n) (u v : List (Fin k)) :
    (univ.filter fun p => act δ (u ++ v) p = q) =
      (univ.filter fun p => act δ u p ∈ (univ.filter fun x => act δ v x = q)) := by
  ext p
  simp only [mem_filter, mem_univ, true_and, act_append]

/-- Removing one representative per class loses no information on
vectors summing to zero in each class. -/
private lemma block_dimension {d : ℕ} (f : Fin n → Fin n)
    (A : Finset (Fin n)) (inj : Set.InjOn f ↑A) (V : Fin d → Fin n → ℚ)
    (zero : ∀ i x, ∑ p ∈ univ.filter (fun p => f p = f x), V i p = 0)
    (indep : LinearIndependent ℚ V) : d ≤ n - A.card := by
  let D := univ \ A
  let W (i : Fin d) (p : ↥D) := V i p.val
  have hw : LinearIndependent ℚ W := by
    rw [Fintype.linearIndependent_iff] at indep ⊢
    intro c hc
    apply indep c
    let g := ∑ i, c i • V i
    have outside (p : Fin n) (hp : p ∉ A) : g p = 0 := by
      have he := congrFun hc (⟨p, mem_sdiff.mpr ⟨mem_univ _, hp⟩⟩ : ↥D)
      simpa only [g, W, sum_apply, Pi.smul_apply, Pi.zero_apply] using he
    funext x
    change g x = 0
    by_cases hx : x ∈ A
    · let S := univ.filter fun p => f p = f x
      have hs : ∑ p ∈ S, g p = 0 := by
        simp only [g, sum_apply, Pi.smul_apply]
        rw [sum_comm]
        apply sum_eq_zero
        intro i _
        rw [← Finset.smul_sum, show ∑ p ∈ S, V i p = 0 from zero i x, smul_zero]
      have hxS : x ∈ S := mem_filter.mpr ⟨mem_univ _, rfl⟩
      rw [sum_eq_single_of_mem x hxS] at hs
      · exact hs
      · exact fun p hp hne => outside p fun ha => hne (inj ha hx (mem_filter.mp hp).2)
    · exact outside x hx
  have hdim := hw.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hdim
  rwa [show D.card = n - A.card by
    rw [show D = univ \ A from rfl, card_sdiff_of_subset (subset_univ _), card_fin]] at hdim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/sync-cardoso-subset-bound.R3.H1.R1.lean#L80-L145 (via LTS Wiki)
/-- A partial fiber T inside the class over y has a short size change.
Center its indicator on that class and pull both back by the same word.
This uses only the constant size of the preimages of that one class. -/
lemma block_change (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (fixed : ∀ x y, (∃ v, act δ v x = act δ v y) → act δ m x = act δ m y)
    (T : Finset (Fin n)) (y : Fin n) (b : ℕ) (hb : 0 < b)
    (inside : ∀ p ∈ T, act δ m p = y)
    (full : ∀ u, (univ.filter fun p => act δ m (act δ u p) = y).card = b)
    (changeSize : ∃ u, (univ.filter fun p => act δ u p ∈ T).card ≠ T.card) :
    ∃ w : List (Fin k), w.length ≤ n - rank δ m ∧
      (univ.filter fun p => act δ w p ∈ T).card ≠ T.card ∧
      ∀ u : List (Fin k), u.length < w.length →
        (univ.filter fun p => act δ u p ∈ T).card = T.card := by
  classical
  let B (w : List (Fin k)) := univ.filter fun p => act δ w p ∈ T
  have ex : ∃ d, ∃ w : List (Fin k), w.length = d ∧ (B w).card ≠ T.card := by
    obtain ⟨u, hu⟩ := changeSize
    exact ⟨_, u, rfl, hu⟩
  obtain ⟨w, hw, hdiff⟩ := Nat.find_spec ex
  have shorter (u : List (Fin k)) (hu : u.length < w.length) : (B u).card = T.card := by
    by_contra hne
    rw [hw] at hu
    exact Nat.find_min ex hu ⟨u, rfl, hne⟩
  let v (u : List (Fin k)) (p : Fin n) : ℚ :=
    (if act δ u p ∈ T then (b : ℚ) else 0) -
    (if act δ m (act δ u p) = y then (T.card : ℚ) else 0)
  have hsum (u : List (Fin k)) : (∑ p, v u p) = 0 ↔ (B u).card = T.card := by
    have hn : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    simp only [v, B, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
      full u, sub_eq_zero]
    rw [mul_comm (b : ℚ), mul_left_inj' hn, Nat.cast_inj]
  have support (u : List (Fin k)) (x : Fin n) (hx : v u x ≠ 0) :
      act δ (u ++ m) x = y := by
    rw [act_append]
    by_contra h
    have h' : act δ u x ∉ T := fun hmem => h (inside _ hmem)
    exact hx (by simp [v, h, h'])
  let F (i : Fin w.length) := v (w.drop (i.val + 1))
  have zero (i : Fin w.length) (x : Fin n) :
      ∑ p ∈ univ.filter (fun p => act δ m p = act δ m x), F i p = 0 := by
    by_cases h : ∃ z, act δ m z = act δ m x ∧ F i z ≠ 0
    · obtain ⟨z, hz, hn⟩ := h
      refine (sum_subset (subset_univ _) ?_).trans ((hsum _).mpr (shorter _ ?_))
      · intro p hp hno
        by_contra hne
        have he := fixed p z ⟨_, (support _ p hne).trans (support _ z hn).symm⟩
        exact hno (mem_filter.mpr ⟨hp, he.trans hz⟩)
      · rw [List.length_drop]
        omega
    · exact sum_eq_zero fun p hp => Classical.byContradiction fun hn => h ⟨p, (mem_filter.mp hp).2, hn⟩
  let L (i : Fin w.length) : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun f => ∑ p, f (act δ (w.take (i.val + 1)) p)
      map_add' := by intros; simp [sum_add_distrib]
      map_smul' := by intros; simp [mul_sum] }
  have test (i j : Fin w.length) :
      L i (F j) = ∑ p, v (w.take (i.val + 1) ++ w.drop (j.val + 1)) p := by
    simp [L, F, v, act_append]
  have hind : LinearIndependent ℚ F := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra h
    let I := univ.filter fun i => c i ≠ 0
    have hI : I.Nonempty := by
      obtain ⟨i, hi⟩ := not_forall.mp h
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    let i := I.min' hI
    have hi : c i ≠ 0 := (mem_filter.mp (I.min'_mem hI)).2
    have hz := congrArg (L i) hc
    rw [map_zero, map_sum, sum_eq_single i] at hz
    · rw [map_smul, smul_eq_mul, test, List.take_append_drop] at hz
      exact hdiff ((hsum w).mp ((mul_eq_zero.mp hz).resolve_left hi))
    · intro j _ hji
      rw [map_smul, smul_eq_mul]
      by_cases hj : c j = 0
      · exact mul_eq_zero.mpr (.inl hj)
      have hij : i < j := lt_of_le_of_ne
        (I.min'_le j (mem_filter.mpr ⟨mem_univ _, hj⟩)) (Ne.symm hji)
      rw [test]
      apply mul_eq_zero.mpr
      right
      apply (hsum _).mpr
      by_contra hbad
      have hlen : (w.take (i.val + 1) ++ w.drop (j.val + 1)).length < Nat.find ex := by
        rw [List.length_append, List.length_take, List.length_drop]
        omega
      exact Nat.find_min ex hlen ⟨_, rfl, hbad⟩
    · simp
  have inj : Set.InjOn (act δ m) ↑(univ.image (act δ m)) := by
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    rw [image_image, show act δ m ∘ act δ m = act δ (m ++ m) from
      funext fun p => (act_append δ m m p).symm]
    exact hm _
  exact ⟨w, block_dimension _ _ inj F zero hind, hdiff, shorter⟩

/-- A largest fiber cannot shrink under even a single letter.
Pulling it back along paths from every state proves uniformity. -/
lemma uniform_blocks (δ : Aut n k) (m : List (Fin k)) (hn : 0 < n)
    (hc : ∀ p q, ∃ w, act δ w p = q)
    (fixed : ∀ x y, (∃ v, act δ v x = act δ v y) → act δ m x = act δ m y)
    (balance : ∀ (v : List (Fin k)) (q : Fin n),
      let T := univ.filter fun p => act δ v p = q
      (∃ a, (univ.filter fun p => δ p a ∈ T).card < T.card) →
      ∃ a, T.card < (univ.filter fun p => δ p a ∈ T).card) :
    ∃ b : ℕ, 0 < b ∧ n = rank δ m * b ∧
      (∀ x, (univ.filter fun p => act δ m p = act δ m x).card = b) ∧
      (∀ v q, (univ.filter fun p => act δ v p = q).card ≤ b) ∧
      ∀ v q, (univ.filter fun p => act δ v p = q).card = b →
        ∀ u, (univ.filter fun p => act δ (u ++ v) p = q).card = b := by
  let F (v : List (Fin k)) (q : Fin n) := univ.filter fun p => act δ v p = q
  let I := univ.image (act δ m)
  have mem (x : Fin n) : act δ m x ∈ I := mem_image_of_mem _ (mem_univ x)
  obtain ⟨y, hy, hmax⟩ := I.exists_max_image (fun q => (F m q).card)
    ⟨_, mem ⟨0, hn⟩⟩
  obtain ⟨z, hz, hzy⟩ := mem_image.mp hy
  let b := (F m y).card
  have hb : 0 < b := card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, hzy⟩⟩
  have sub (v : List (Fin k)) (q x : Fin n) (he : act δ v x = q) :
      F v q ⊆ F m (act δ m x) := by
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _, fixed p x ⟨v, (mem_filter.mp hp).2.trans he.symm⟩⟩
  have bound (v : List (Fin k)) (q : Fin n) : (F v q).card ≤ b := by
    by_cases h : 0 < (F v q).card
    · obtain ⟨x, hx⟩ := card_pos.mp h
      exact (card_le_card (sub v q x (mem_filter.mp hx).2)).trans (hmax _ (mem x))
    · omega
  have full (v : List (Fin k)) (q : Fin n) (he : (F v q).card = b)
      (u : List (Fin k)) : (F (u ++ v) q).card = b := by
    induction u with
    | nil => exact he
    | cons a u ih =>
      apply le_antisymm (bound _ _)
      by_contra! h
      have drop : (univ.filter fun p => δ p a ∈ F (u ++ v) q).card <
          (F (u ++ v) q).card := by
        rw [ih]
        simpa [F, act] using h
      obtain ⟨c, hc'⟩ := balance (u ++ v) q ⟨a, drop⟩
      have rise : (F (u ++ v) q).card < (F ((c :: u) ++ v) q).card := by
        simpa [F, act] using hc'
      exact (not_lt_of_ge (bound _ _)) (ih ▸ rise)
  have uniform (x : Fin n) : (F m (act δ m x)).card = b := by
    obtain ⟨u, hu⟩ := hc x z
    have he : act δ (u ++ m) x = y := by rw [act_append, hu, hzy]
    exact le_antisymm (bound _ _) ((full m y rfl u).symm.le.trans
      (card_le_card (sub (u ++ m) y x he)))
  refine ⟨b, hb, ?_, uniform, bound, full⟩
  have total : ∑ q ∈ I, (F m q).card = n :=
    (card_eq_sum_card_image (act δ m) univ).symm.trans (card_fin n)
  calc
    n = ∑ q ∈ I, (F m q).card := total.symm
    _ = ∑ _q ∈ I, b := by
      apply sum_congr rfl
      intro q hq
      obtain ⟨x, _, rfl⟩ := mem_image.mp hq
      exact uniform x
    _ = rank δ m * b := by rw [sum_const, smul_eq_mul]; rfl

/-- The first letter of a shortest change can always be chosen
to make the change positive. -/
lemma grow (δ : Aut n k) (m : List (Fin k)) (hm : ∀ w, rank δ m ≤ rank δ w)
    (hc : ∀ p q, ∃ w, act δ w p = q)
    (fixed : ∀ x y, (∃ v, act δ v x = act δ v y) → act δ m x = act δ m y)
    (balance : ∀ (v : List (Fin k)) (q : Fin n),
      let T := univ.filter fun p => act δ v p = q
      (∃ a, (univ.filter fun p => δ p a ∈ T).card < T.card) →
      ∃ a, T.card < (univ.filter fun p => δ p a ∈ T).card)
    (b : ℕ)
    (uniform : ∀ x, (univ.filter fun p => act δ m p = act δ m x).card = b)
    (full : ∀ v q, (univ.filter fun p => act δ v p = q).card = b →
      ∀ u, (univ.filter fun p => act δ (u ++ v) p = q).card = b)
    (v : List (Fin k)) (q : Fin n)
    (hp : 0 < (univ.filter fun p => act δ v p = q).card)
    (hs : (univ.filter fun p => act δ v p = q).card < b) :
    ∃ u : List (Fin k), u.length ≤ n - rank δ m ∧
      (univ.filter fun p => act δ v p = q).card <
      (univ.filter fun p => act δ (u ++ v) p = q).card := by
  let T := univ.filter fun p => act δ v p = q
  obtain ⟨x, hx⟩ := card_pos.mp hp
  have inside (p : Fin n) (h : p ∈ T) : act δ m p = act δ m x :=
    fixed p x ⟨v, (mem_filter.mp h).2.trans (mem_filter.mp hx).2.symm⟩
  have stable (u : List (Fin k)) :
      (univ.filter fun p => act δ m (act δ u p) = act δ m x).card = b := by
    simpa only [act_append] using full _ _ (uniform x) u
  obtain ⟨z, hz⟩ := hc (act δ m x) x
  have bigger : T.card < (univ.filter fun p => act δ (m ++ z) p ∈ T).card := by
    apply lt_of_lt_of_le hs
    refine (uniform x).symm.le.trans (card_le_card ?_)
    intro p h
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [act_append, (mem_filter.mp h).2, hz]
    exact hx
  obtain ⟨w, hw, hne, hmin⟩ := block_change δ m hm fixed T _ b (hp.trans hs)
    inside stable ⟨m ++ z, bigger.ne'⟩
  rcases lt_or_gt_of_ne hne with lt | gt
  · cases w with
    | nil =>
      have he : (univ.filter fun p => act δ [] p ∈ T) = T := by
        ext p
        simp only [mem_filter, mem_univ, true_and]
        exact Iff.rfl
      exact (lt.ne (congrArg card he)).elim
    | cons a u =>
      let U := univ.filter fun p => act δ (u ++ v) p = q
      have hu : U.card = T.card := by unfold U; rw [pull]; exact hmin u (by simp)
      have step (c : Fin k) : (univ.filter fun p => δ p c ∈ U) =
          (univ.filter fun p => act δ (c :: u) p ∈ T) := by
        apply filter_congr
        intro p _
        rw [show U = univ.filter fun p => act δ u p ∈ T from pull δ q u v, mem_filter]
        exact and_iff_right (mem_univ _)
      have drop : (univ.filter fun p => δ p a ∈ U).card < U.card := by
        rw [hu, step]
        exact lt
      obtain ⟨c, rise⟩ := balance (u ++ v) q ⟨a, drop⟩
      change U.card < (univ.filter fun p => δ p c ∈ U).card at rise
      rw [hu, step] at rise
      refine ⟨c :: u, hw, ?_⟩
      rw [pull]
      exact rise
  · exact ⟨w, hw, by rw [pull]; exact gt⟩

private lemma complete_fiber (δ : Aut n k) (b D : ℕ)
    (bound : ∀ v q, (univ.filter fun p => act δ v p = q).card ≤ b)
    (inc : ∀ v q, 0 < (univ.filter fun p => act δ v p = q).card →
      (univ.filter fun p => act δ v p = q).card < b →
      ∃ u : List (Fin k), u.length ≤ D ∧
        (univ.filter fun p => act δ v p = q).card <
        (univ.filter fun p => act δ (u ++ v) p = q).card)
    (q : Fin n) (d : ℕ) (v : List (Fin k))
    (hp : 0 < (univ.filter fun p => act δ v p = q).card)
    (hd : b ≤ (univ.filter fun p => act δ v p = q).card + d) :
    ∃ u : List (Fin k), u.length ≤ d * D ∧
      (univ.filter fun p => act δ (u ++ v) p = q).card = b := by
  induction d generalizing v with
  | zero =>
    exact ⟨[], Nat.zero_le _, le_antisymm (bound v q) (by simpa using hd)⟩
  | succ d ih =>
    rcases (bound v q).eq_or_lt with he | hs
    · exact ⟨[], Nat.zero_le _, he⟩
    obtain ⟨w, hw, hh⟩ := inc v q hp hs
    obtain ⟨u, hu, he⟩ := ih (w ++ v) (hp.trans hh) (by omega)
    exact ⟨u ++ w, by rw [List.length_append, Nat.succ_mul]; omega, by
      rwa [List.append_assoc]⟩

/-- Once r fibers are full, any further nonempty fiber would make
the sum of their sizes exceed n. -/
private lemma count_full (δ : Aut n k) (w : List (Fin k)) (b : ℕ) (hb : 0 < b)
    (A : Finset (Fin n)) (hn : n = A.card * b)
    (ha : ∀ x ∈ A, (univ.filter fun p => act δ w p = x).card = b) :
    rank δ w ≤ A.card := by
  let I := univ.image (act δ w)
  let f (q : Fin n) := (univ.filter fun p => act δ w p = q).card
  by_contra! h
  obtain ⟨q, hq, hnq⟩ := exists_mem_notMem_of_card_lt_card (show A.card < I.card from h)
  have sub : insert q A ⊆ I := by
    apply insert_subset hq
    intro x hx
    have hp : 0 < f x := hb.trans_eq (ha x hx).symm
    obtain ⟨p, hp⟩ := card_pos.mp hp
    exact mem_image.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  have sumA : ∑ x ∈ A, f x = n := by
    calc
      _ = ∑ _x ∈ A, b := sum_congr rfl ha
      _ = n := by rw [sum_const, smul_eq_mul]; exact hn.symm
  have total : ∑ x ∈ I, f x = n :=
    (card_eq_sum_card_image (act δ w) univ).symm.trans (card_fin n)
  have le := sum_le_sum_of_subset (f := f) sub
  rw [sum_insert hnq, sumA, total] at le
  obtain ⟨p, hp, he⟩ := mem_image.mp hq
  have pos : 0 < f q := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, he⟩⟩
  omega

lemma phase_count (n r b : ℕ) (h : n = r*b) : r*(b-1) = n-r := by
  rw [Nat.mul_sub, Nat.mul_one, h]

/-- The quadratic minimum rank bound for strongly connected automata
with a fixed kernel and compensation on fibers. -/
theorem fixed_kernel_bound (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w) (hn : 0 < n)
    (hc : ∀ p q, ∃ w, act δ w p = q)
    (fixed : ∀ x y, (∃ v, act δ v x = act δ v y) → act δ m x = act δ m y)
    (balance : ∀ (v : List (Fin k)) (q : Fin n),
      let T := univ.filter fun p => act δ v p = q
      (∃ a, (univ.filter fun p => δ p a ∈ T).card < T.card) →
      ∃ a, T.card < (univ.filter fun p => δ p a ∈ T).card) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  obtain ⟨b, hb, size, uniform, bound, full⟩ := uniform_blocks δ m hn hc fixed balance
  let r := rank δ m
  let D := n - r
  let F (w : List (Fin k)) (x : Fin n) := univ.filter fun p => act δ w p = x
  have step := grow δ m hm hc fixed balance b uniform full
  have phases (t : ℕ) (ht : t ≤ r) :
      ∃ (w : List (Fin k)) (A : Finset (Fin n)), A.card = t ∧
        w.length ≤ t * (b-1) * D ∧ ∀ x ∈ A, (F w x).card = b := by
    induction t with
    | zero => exact ⟨[], ∅, rfl, Nat.zero_le _, by simp⟩
    | succ t ih =>
      obtain ⟨w, A, hA, hw, ha⟩ := ih (by omega)
      have lt : A.card < (univ.image (act δ w)).card :=
        hA.trans_lt (lt_of_lt_of_le ht (hm w))
      obtain ⟨q, hq, hno⟩ := exists_mem_notMem_of_card_lt_card lt
      obtain ⟨p, hp, he⟩ := mem_image.mp hq
      have pos : 0 < (F w q).card := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, he⟩⟩
      obtain ⟨u, hu, doneq⟩ := complete_fiber δ b D bound step q (b-1) w pos
        (show b ≤ (F w q).card + (b-1) by omega)
      refine ⟨u ++ w, insert q A, by rw [card_insert_of_notMem hno, hA], ?_, ?_⟩
      · rw [List.length_append, Nat.succ_mul, Nat.add_mul]
        omega
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact doneq
        · exact full w x (ha x hx) u
  obtain ⟨w, A, hA, hw, ha⟩ := phases r le_rfl
  have ha' : n = A.card * b := by rw [hA]; exact size
  have le := count_full δ w b hb A ha' ha
  rw [hA] at le
  refine ⟨w, le_antisymm le (hm _), ?_⟩
  rw [phase_count n r b size] at hw
  rw [pow_two]
  exact hw

/-- Some pair merged by a word remains distinct under m. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k) (m : List (Fin k)),
    (∀ v, rank δ m ≤ rank δ v) → 2 ≤ rank δ m →
    3 * (rank δ m + 1) ≤ n →
    (∀ p q, ∃ w, act δ w p = q) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∈ univ.image (act δ v)) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∉ univ.image (act δ v)) →
    (∀ h : ℕ, 4 ≤ h → n < h * (rank δ m + 1) →
      ∀ (v : List (Fin k)) (q : Fin n),
      v.length ≤ (univ.filter fun p => act δ v p = q).card →
      ∃ u, (univ.filter fun p => act δ (u ++ v) p = q).card < h) →
    ∀ F : Finset (Finset (Fin n)),
    (∀ A, A ∈ F ↔ ∃ v, rank δ v = rank δ m ∧ A = univ.image (act δ v)) →
    n - rank δ m < 2*(F.card-1) →
    (∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ ∃ x, x ∈ A ∧ x ∈ B) →
    (∀ u : List (Fin k), u.length ≤ n - rank δ m → rank δ m < rank δ u →
      ∀ C P : Finset (Finset (Fin n)), C ⊆ F →
      (∀ x ∈ univ.image (act δ u), ∃ A ∈ C, x ∈ A) →
      (∀ A ∈ C, ∀ B ∈ C, ∀ w, A.image (act δ w) ≠ B.image (act δ w) →
        A.image (act δ w) ∆ B.image (act δ w) ∈ P) →
      (n - rank δ m)^2 < u.length + ∑ i ∈ range (C.card-1), (P.card+1 - (i+2).choose 2)) →
    (∃ x y, (∃ v, act δ v x = act δ v y) ∧ act δ m x ≠ act δ m y) →
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2

/-- All mergeable pairs are identified by m, but some fiber can
shrink under a letter and cannot grow under any letter. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k) (m : List (Fin k)),
    (∀ v, rank δ m ≤ rank δ v) → 2 ≤ rank δ m →
    3 * (rank δ m + 1) ≤ n →
    (∀ p q, ∃ w, act δ w p = q) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∈ univ.image (act δ v)) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∉ univ.image (act δ v)) →
    (∀ h : ℕ, 4 ≤ h → n < h * (rank δ m + 1) →
      ∀ (v : List (Fin k)) (q : Fin n),
      v.length ≤ (univ.filter fun p => act δ v p = q).card →
      ∃ u, (univ.filter fun p => act δ (u ++ v) p = q).card < h) →
    ∀ F : Finset (Finset (Fin n)),
    (∀ A, A ∈ F ↔ ∃ v, rank δ v = rank δ m ∧ A = univ.image (act δ v)) →
    n - rank δ m < 2*(F.card-1) →
    (∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ ∃ x, x ∈ A ∧ x ∈ B) →
    (∀ u : List (Fin k), u.length ≤ n - rank δ m → rank δ m < rank δ u →
      ∀ C P : Finset (Finset (Fin n)), C ⊆ F →
      (∀ x ∈ univ.image (act δ u), ∃ A ∈ C, x ∈ A) →
      (∀ A ∈ C, ∀ B ∈ C, ∀ w, A.image (act δ w) ≠ B.image (act δ w) →
        A.image (act δ w) ∆ B.image (act δ w) ∈ P) →
      (n - rank δ m)^2 < u.length + ∑ i ∈ range (C.card-1), (P.card+1 - (i+2).choose 2)) →
    (∀ x y, (∃ v, act δ v x = act δ v y) → act δ m x = act δ m y) →
    (∃ (v : List (Fin k)) (q : Fin n),
      let T := univ.filter fun p => act δ v p = q
      (∃ a, (univ.filter fun p => δ p a ∈ T).card < T.card) ∧
      ∀ a, (univ.filter fun p => δ p a ∈ T).card ≤ T.card) →
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2

theorem main : H1 → H2 → OMA.R_sync_rank_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ n k δ m hm hr hn hc hit miss small F desc many overlap fail
  by_cases fixed : ∀ x y, (∃ v, act δ v x = act δ v y) → act δ m x = act δ m y
  · by_cases bad : ∃ (v : List (Fin k)) (q : Fin n),
        let T := univ.filter fun p => act δ v p = q
        (∃ a, (univ.filter fun p => δ p a ∈ T).card < T.card) ∧
        ∀ a, (univ.filter fun p => δ p a ∈ T).card ≤ T.card
    · exact h₂ n k δ m hm hr hn hc hit miss small F desc many overlap fail fixed bad
    apply fixed_kernel_bound δ m hm (by omega) hc fixed
    intro v q T drop
    by_contra! no
    exact bad ⟨v, q, drop, no⟩
  · apply h₁ n k δ m hm hr hn hc hit miss small F desc many overlap fail
    push Not at fixed
    exact fixed

end OMA.R_sync_rank_conjecture_R2_H2_R1_H2_R1_H2_R1

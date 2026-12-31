import OMAStatements.S_mo_138287_c2

/-!
Proof for `mo-138287-c2`.
1. Necessity of `IsFeasibleCount G c`: for each vertex `v`, the gaps between consecutive
   occurrences of `v` contain distinct indices `t` with `G.Adj v s[t]`, so
   `s.count v - 1 ≤ ∑ u ∈ G.neighborFinset v, s.count u`.
2. Sufficiency by strong induction on `k = ∑ v, c v` with an independent blocked set `B`
   and invariant `∀ v, c v ≤ (if v ∈ B then 0 else 1) + ∑ u ∈ G.neighborFinset v, c u`:
   if some unblocked vertex `v` is tight (`c v = 1 + ∑_{u ∈ N(v)} c u`), append `v` (tight
   unblocked vertices form an independent set, so no neighbour is tight); otherwise pick any
   unblocked vertex with `c v > 0` (exists because `B` is independent).
3. Tight upper bound `iff` and attainment follow immediately from the count-vector bijection
   and finiteness of `{c : V → ℕ | ∑ c = k}`.
4. LP weak duality sums `c v * (w v + ∑_{u ∈ N(v)} y u) ≤ c v * (lam + y v)` over `v`.
5. `K_2` closed form for all `k > 0` follows from `c true ≤ 1 + c false`, `c false ≤ 1 + c true`,
   and the alternating sequence starting at `max a b`; `k = 3` follows by `cases`.
-/

namespace MO138287C2

open OMA.S_mo_138287_c2

private lemma list_sum_map_eq_sum_count {V : Type} [Fintype V] [DecidableEq V]
    (s : List V) (w : V → ℝ) :
    (s.map w).sum = ∑ v : V, (s.count v : ℝ) * w v := by
  induction s with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hcnt : ∀ v : V, ((a :: t).count v : ℝ) * w v =
        (if v = a then w a else 0) + (t.count v : ℝ) * w v := fun v => by
      by_cases h : v = a
      · subst h; simp [List.count_cons_self]; ring
      · simp [List.count_cons_of_ne (Ne.symm h), h]
    calc w a + ∑ v : V, (t.count v : ℝ) * w v
        = (∑ v : V, if v = a then w a else 0) + ∑ v : V, (t.count v : ℝ) * w v := by simp
      _ = ∑ v : V, ((if v = a then w a else 0) + (t.count v : ℝ) * w v) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ v : V, ((a :: t).count v : ℝ) * w v := Finset.sum_congr rfl fun v _ => (hcnt v).symm

private lemma list_count_eq_card_filter {V : Type} [DecidableEq V] (s : List V) (v : V) :
    s.count v = (Finset.univ.filter fun i : Fin s.length => s[i.val] = v).card := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have hsplit : (Finset.univ.filter fun i : Fin (t.length + 1) => (a :: t)[i.val] = v).card =
        (if a = v then 1 else 0) + (Finset.univ.filter fun i : Fin t.length => t[i.val] = v).card := by
      have heq : (Finset.univ.filter fun i : Fin (t.length + 1) => (a :: t)[i.val] = v) =
          (if a = v then {0} else ∅) ∪
          (Finset.univ.filter fun i : Fin t.length => t[i.val] = v).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext i; refine Fin.cases ?_ ?_ i
        · by_cases h : a = v <;> simp [h]
        · intro j; by_cases h : a = v <;> simp [h, Fin.succ_ne_zero]
      rw [heq, Finset.card_union_of_disjoint]
      · rw [Finset.card_map]; by_cases h : a = v <;> simp [h]
      · by_cases h : a = v
        · simp [h, Fin.succ_ne_zero]
        · simp [h]
    change (a :: t).count v = (Finset.univ.filter fun i : Fin (t.length + 1) => (a :: t)[i.val] = v).card
    rw [hsplit, ← ih]
    by_cases h : a = v
    · subst h; simp [List.count_cons_self, add_comm]
    · simp [List.count_cons_of_ne h, h]

private lemma validSeq_necessary {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : List V) (hv : ValidSeq G s) :
    IsFeasibleCount G (fun v => s.count v) := by
  intro v
  let P : Finset (Fin s.length) := Finset.univ.filter fun i => s[i.val] = v
  let Q : Finset (Fin s.length) := Finset.univ.filter fun i => G.Adj v s[i.val]
  have hPcard : P.card = s.count v := (list_count_eq_card_filter s v).symm
  have hQcard : Q.card = ∑ u ∈ G.neighborFinset v, s.count u := by
    have hdisj : Q = (G.neighborFinset v).biUnion fun u => Finset.univ.filter fun i : Fin s.length => s[i.val] = u := by
      ext i; simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => ⟨s[i.val], h, rfl⟩, fun ⟨u, hu, heq⟩ => heq ▸ hu⟩
    rw [hdisj, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun u _ => (list_count_eq_card_filter s u).symm
    · intro u1 _ u2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
  dsimp only []
  rw [← hPcard, ← hQcard]
  cases hpc : P.card with
  | zero => omega
  | succ m =>
    let e := P.orderIsoOfFin hpc
    have hgap : ∀ r : Fin m, ∃ t : Fin s.length, e r.castSucc < t ∧ t < e r.succ ∧ t ∈ Q := by
      intro r
      have hlt : (e r.castSucc).1 < (e r.succ).1 := e.strictMono (Fin.castSucc_lt_succ)
      have he1 : s[(e r.castSucc).1.val] = v := (Finset.mem_filter.mp (e r.castSucc).2).2
      have he2 : s[(e r.succ).1.val] = v := (Finset.mem_filter.mp (e r.succ).2).2
      rcases hv (e r.castSucc).1.val (e r.succ).1.val (e r.castSucc).1.2 (e r.succ).1.2 hlt (he1.trans he2.symm) with
        ⟨t, ht, h1, h2, hadj⟩
      exact ⟨⟨t, ht⟩, h1, h2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [he1] at hadj⟩⟩
    choose f hf1 hf2 hfQ using hgap
    have hfinj : Function.Injective f := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : e a.succ ≤ e b.castSucc := e.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
        have hbad : f a < f b := lt_of_lt_of_le (hf2 a) hle |>.trans (hf1 b)
        exact hbad.ne hab
      · have hle : e b.succ ≤ e a.castSucc := e.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
        have hbad : f b < f a := lt_of_lt_of_le (hf2 b) hle |>.trans (hf1 a)
        exact hbad.ne hab.symm
    have hsub : Finset.univ.image f ⊆ Q := by
      intro t ht; rcases Finset.mem_image.mp ht with ⟨r, _, rfl⟩; exact hfQ r
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin] at hle
    omega

private def ValidAfter {V : Type} [DecidableEq V] (G : SimpleGraph V) (B : Finset V) (s : List V) : Prop :=
  ValidSeq G s ∧ ∀ (j : ℕ) (hj : j < s.length), s[j] ∈ B →
    ∃ (t : ℕ) (ht : t < s.length), t < j ∧ G.Adj s[j] s[t]

private lemma validSeq_sufficient_aux {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (B : Finset V) (c : V → ℕ),
      (∑ v : V, c v) = k →
      (∀ u ∈ B, ∀ w ∈ B, ¬ G.Adj u w) →
      (∀ v : V, c v ≤ (if v ∈ B then 0 else 1) + ∑ u ∈ G.neighborFinset v, c u) →
      ∃ s : List V, ValidAfter G B s ∧ ∀ v : V, s.count v = c v := by
  intro k
  induction k with
  | zero =>
    intro B c hsum _ _
    have hc0 : ∀ v : V, c v = 0 := fun v =>
      (Finset.sum_eq_zero_iff.mp hsum) v (Finset.mem_univ v)
    exact ⟨[], ⟨fun _ _ hi => by simp at hi, fun _ hj => by simp at hj⟩,
      fun v => by simp [hc0 v]⟩
  | succ k ih =>
    intro B c hsum hind hinv
    let T : Finset V := Finset.univ.filter fun v =>
      v ∉ B ∧ c v = 1 + ∑ u ∈ G.neighborFinset v, c u
    have hpick : ∃ v : V, 0 < c v ∧ v ∉ B ∧
        (∀ u ∈ G.neighborFinset v, u ∉ B → c u ≤ ∑ w ∈ G.neighborFinset u, c w) := by
      by_cases hT : T.Nonempty
      · rcases hT with ⟨v, hv⟩
        rcases (Finset.mem_filter.mp hv).2 with ⟨hvB, hveq⟩
        refine ⟨v, by omega, hvB, fun u hu huB => ?_⟩
        have hiu := hinv u
        simp only [huB, ↓reduceIte] at hiu
        by_contra hgt; push Not at hgt
        have hueq : c u = 1 + ∑ w ∈ G.neighborFinset u, c w := by omega
        have huv : u ∈ G.neighborFinset v := hu
        have hvu : v ∈ G.neighborFinset u :=
          (SimpleGraph.mem_neighborFinset G u v).mpr ((SimpleGraph.mem_neighborFinset G v u).mp hu).symm
        have h1 : c u ≤ ∑ w ∈ G.neighborFinset v, c w :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) huv
        have h2 : c v ≤ ∑ w ∈ G.neighborFinset u, c w :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hvu
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        have hex : ∃ w : V, 0 < c w := by
          by_contra hall; push Not at hall
          have : ∑ v : V, c v = 0 := Finset.sum_eq_zero fun v _ => Nat.eq_zero_of_le_zero (hall v)
          omega
        rcases hex with ⟨w, hw⟩
        have hex_unb : ∃ v : V, 0 < c v ∧ v ∉ B := by
          by_cases hwB : w ∈ B
          · have hwi := hinv w
            simp only [hwB, ↓reduceIte, zero_add] at hwi
            have hsn : 0 < ∑ u ∈ G.neighborFinset w, c u := by omega
            have hne : ∃ u ∈ G.neighborFinset w, 0 < c u := by
              by_contra hall; push Not at hall
              have : ∑ u ∈ G.neighborFinset w, c u = 0 :=
                Finset.sum_eq_zero fun u hu => Nat.eq_zero_of_le_zero (hall u hu)
              omega
            rcases hne with ⟨u, hu, hcu⟩
            exact ⟨u, hcu, fun huB => hind w hwB u huB ((SimpleGraph.mem_neighborFinset G w u).mp hu)⟩
          · exact ⟨w, hw, hwB⟩
        rcases hex_unb with ⟨v, hcv, hvB⟩
        refine ⟨v, hcv, hvB, fun u _ huB => ?_⟩
        have hiu := hinv u
        simp only [huB, ↓reduceIte] at hiu
        have hnotT : u ∉ T := by rw [hT]; exact Finset.notMem_empty u
        have hne : c u ≠ 1 + ∑ w ∈ G.neighborFinset u, c w := fun heq =>
          hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB, heq⟩)
        omega
    rcases hpick with ⟨v, hcv, hvB, hno_tight⟩
    let c' : V → ℕ := Function.update c v (c v - 1)
    let B' : Finset V := insert v (B.filter fun u => ¬ G.Adj v u)
    have hsum' : (∑ w : V, c' w) = k := by
      have h1 : (∑ w : V, c w) = c v + ∑ w ∈ Finset.univ.erase v, c w :=
        (Finset.add_sum_erase Finset.univ c (Finset.mem_univ v)).symm
      have h2 : (∑ w : V, c' w) = c' v + ∑ w ∈ Finset.univ.erase v, c' w :=
        (Finset.add_sum_erase Finset.univ c' (Finset.mem_univ v)).symm
      have heq_er : ∑ w ∈ Finset.univ.erase v, c' w = ∑ w ∈ Finset.univ.erase v, c w :=
        Finset.sum_congr rfl fun w hw => Function.update_of_ne (Finset.ne_of_mem_erase hw) _ _
      have hv' : c' v = c v - 1 := Function.update_self _ _ _
      omega
    have hind' : ∀ u ∈ B', ∀ w ∈ B', ¬ G.Adj u w := by
      intro u hu w hw hadj
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact G.loopless.irrefl w hadj
        · exact (Finset.mem_filter.mp hw').2 hadj
      · rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact (Finset.mem_filter.mp hu').2 hadj.symm
        · exact hind u (Finset.mem_filter.mp hu').1 w (Finset.mem_filter.mp hw').1 hadj
    have hinv' : ∀ w : V, c' w ≤ (if w ∈ B' then 0 else 1) + ∑ u ∈ G.neighborFinset w, c' u := by
      intro w
      by_cases hwv : w = v
      · subst hwv
        have hmem : w ∈ B' := Finset.mem_insert_self _ _
        simp only [hmem, ↓reduceIte, zero_add]
        have heq_s : ∑ u ∈ G.neighborFinset w, c' u = ∑ u ∈ G.neighborFinset w, c u :=
          Finset.sum_congr rfl fun u hu => Function.update_of_ne
            (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G w u).mp hu)).symm _ _
        have hwi := hinv w
        simp only [hvB, ↓reduceIte] at hwi
        have : c' w = c w - 1 := Function.update_self _ _ _
        omega
      · have hc'w : c' w = c w := Function.update_of_ne hwv _ _
        rw [hc'w]
        by_cases hadj : G.Adj v w
        · have hnmem : w ∉ B' := by
            simp only [B', Finset.mem_insert, Finset.mem_filter, hwv, false_or, not_and, not_not]
            intro _; exact hadj
          simp only [hnmem, ↓reduceIte]
          have hvn : v ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G w v).mpr hadj.symm
          have h1 := (Finset.add_sum_erase (G.neighborFinset w) c hvn).symm
          have h2 := (Finset.add_sum_erase (G.neighborFinset w) c' hvn).symm
          have heq_er : ∑ u ∈ (G.neighborFinset w).erase v, c' u = ∑ u ∈ (G.neighborFinset w).erase v, c u :=
            Finset.sum_congr rfl fun u hu => Function.update_of_ne (Finset.ne_of_mem_erase hu) _ _
          have hv' : c' v = c v - 1 := Function.update_self _ _ _
          have hbound : c w ≤ ∑ u ∈ G.neighborFinset w, c u := by
            by_cases hwB : w ∈ B
            · have hwi := hinv w; simp only [hwB, ↓reduceIte, zero_add] at hwi; exact hwi
            · exact hno_tight w ((SimpleGraph.mem_neighborFinset G v w).mpr hadj) hwB
          omega
        · have hmem_iff : w ∈ B' ↔ w ∈ B := by
            simp only [B', Finset.mem_insert, Finset.mem_filter, hwv, false_or, hadj, not_false_eq_true, and_true]
          have heq_s : ∑ u ∈ G.neighborFinset w, c' u = ∑ u ∈ G.neighborFinset w, c u :=
            Finset.sum_congr rfl fun u hu => Function.update_of_ne
              (fun huv => hadj (by
                have ha := (SimpleGraph.mem_neighborFinset G w u).mp hu
                rw [huv] at ha; exact ha.symm)) _ _
          rw [heq_s]
          have hwi := hinv w
          by_cases hwB : w ∈ B
          · have hwB' : w ∈ B' := hmem_iff.mpr hwB
            simp only [hwB, hwB', ↓reduceIte] at hwi ⊢; exact hwi
          · have hwB' : w ∉ B' := hmem_iff.not.mpr hwB
            simp only [hwB, hwB', ↓reduceIte] at hwi ⊢; exact hwi
    rcases ih B' c' hsum' hind' hinv' with ⟨s', ⟨hs'val, hs'after⟩, hs'cnt⟩
    refine ⟨v :: s', ⟨?_, ?_⟩, ?_⟩
    · intro i j hi hj hij heq
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          have hj' : j' < s'.length := by simp at hj; omega
          have heq' : s'[j'] = v := by simpa using heq.symm
          have hmem : s'[j'] ∈ B' := by rw [heq']; exact Finset.mem_insert_self _ _
          rcases hs'after j' hj' hmem with ⟨t', ht', ht'lt, hadj⟩
          refine ⟨t' + 1, by simp; omega, by omega, by omega, ?_⟩
          have : (v :: s')[0] = v := rfl
          have : (v :: s')[t' + 1] = s'[t'] := rfl
          rwa [heq'] at hadj
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          have hi' : i' < s'.length := by simp at hi; omega
          have hj' : j' < s'.length := by simp at hj; omega
          have heq' : s'[i'] = s'[j'] := by simpa using heq
          rcases hs'val i' j' hi' hj' (by omega) heq' with ⟨t', ht', h1, h2, hadj⟩
          exact ⟨t' + 1, by simp; omega, by omega, by omega, hadj⟩
    · intro j hj hmemB
      cases j with
      | zero => exact absurd hmemB hvB
      | succ j' =>
        have hj' : j' < s'.length := by simp at hj; omega
        by_cases hadj : G.Adj v s'[j']
        · exact ⟨0, by simp, by omega, hadj.symm⟩
        · have hmemB' : s'[j'] ∈ B' :=
            Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hmemB, hadj⟩)
          rcases hs'after j' hj' hmemB' with ⟨t', ht', htl, hadj'⟩
          exact ⟨t' + 1, by simp; omega, by omega, hadj'⟩
    · intro w
      by_cases hwv : w = v
      · subst hwv
        rw [List.count_cons_self, hs'cnt]
        have : c' w = c w - 1 := Function.update_self _ _ _
        omega
      · rw [List.count_cons_of_ne (Ne.symm hwv), hs'cnt]
        exact Function.update_of_ne hwv _ _

private lemma validSeq_iff_feasible {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) :
    (∃ s : List V, ValidSeq G s ∧ ∀ v : V, s.count v = c v) ↔ IsFeasibleCount G c := by
  constructor
  · rintro ⟨s, hv, hcnt⟩
    have := validSeq_necessary G s hv
    intro v; have hv' := this v
    simpa only [hcnt] using hv'
  · intro hf
    rcases validSeq_sufficient_aux G (∑ v : V, c v) ∅ c rfl (fun _ h => absurd h (Finset.notMem_empty _))
      (fun v => by simpa using hf v) with ⟨s, hs, hcnt⟩
    exact ⟨s, hs.1, hcnt⟩

private lemma list_length_eq_sum_count {V : Type} [Fintype V] [DecidableEq V] (s : List V) :
    s.length = ∑ v : V, s.count v := by
  have h := list_sum_map_eq_sum_count s (fun _ => (1 : ℝ))
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

private lemma k2_upper (a b : ℝ) (k : ℕ) (hk : 0 < k) (s : List Bool)
    (hv : ValidSeq (⊤ : SimpleGraph Bool) s) (hl : s.length = k) :
    (s.map (weight a b)).sum ≤ (((k + 1) / 2 : ℕ) : ℝ) * max a b + ((k / 2 : ℕ) : ℝ) * min a b := by
  have hf := validSeq_necessary (⊤ : SimpleGraph Bool) s hv
  have ht_nb : (⊤ : SimpleGraph Bool).neighborFinset true = {false} := by ext x; cases x <;> simp
  have hf_nb : (⊤ : SimpleGraph Bool).neighborFinset false = {true} := by ext x; cases x <;> simp
  have hct : s.count true ≤ 1 + s.count false := by have := hf true; simpa [ht_nb] using this
  have hcf : s.count false ≤ 1 + s.count true := by have := hf false; simpa [hf_nb] using this
  have hsum : s.count true + s.count false = k := by
    have := list_length_eq_sum_count s
    rw [Fintype.sum_bool] at this; omega
  have hval : (s.map (weight a b)).sum = (s.count true : ℝ) * a + (s.count false : ℝ) * b := by
    rw [list_sum_map_eq_sum_count, Fintype.sum_bool]; rfl
  rw [hval]
  have hdiv : ((k + 1) / 2 : ℕ) + (k / 2 : ℕ) = k := by omega
  have hle_t : s.count true ≤ (k + 1) / 2 := by omega
  have hle_f : s.count false ≤ (k + 1) / 2 := by omega
  have hge_t : (k / 2 : ℕ) ≤ s.count true := by omega
  have hge_f : (k / 2 : ℕ) ≤ s.count false := by omega
  have hcast : ∀ m : ℕ, (s.count true : ℝ) * a + (s.count false : ℝ) * b ≤
      (((k + 1) / 2 : ℕ) : ℝ) * max a b + ((k / 2 : ℕ) : ℝ) * min a b := fun _ => by
    by_cases hab : b ≤ a
    · rw [max_eq_left hab, min_eq_right hab]
      have h1 : (s.count true : ℝ) ≤ ((k + 1) / 2 : ℕ) := by exact_mod_cast hle_t
      have h2 : (s.count true : ℝ) + (s.count false : ℝ) = ((k + 1) / 2 : ℕ) + (k / 2 : ℕ) := by
        exact_mod_cast (hsum.trans hdiv.symm)
      have hf_eq : (s.count false : ℝ) = (((k + 1) / 2 : ℕ) : ℝ) + ((k / 2 : ℕ) : ℝ) - (s.count true : ℝ) := by linarith
      rw [hf_eq]
      have hmul := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hab)
      linarith
    · push Not at hab
      rw [max_eq_right hab.le, min_eq_left hab.le]
      have h1 : (s.count false : ℝ) ≤ ((k + 1) / 2 : ℕ) := by exact_mod_cast hle_f
      have h2 : (s.count true : ℝ) + (s.count false : ℝ) = ((k + 1) / 2 : ℕ) + (k / 2 : ℕ) := by
        exact_mod_cast (hsum.trans hdiv.symm)
      have ht_eq : (s.count true : ℝ) = (((k + 1) / 2 : ℕ) : ℝ) + ((k / 2 : ℕ) : ℝ) - (s.count false : ℝ) := by linarith
      rw [ht_eq]
      have hmul := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hab.le)
      linarith
  exact hcast k

private lemma k2_attained (a b : ℝ) (k : ℕ) (_hk : 0 < k) :
    ∃ s : List Bool, ValidSeq (⊤ : SimpleGraph Bool) s ∧ s.length = k ∧
      (s.map (weight a b)).sum = (((k + 1) / 2 : ℕ) : ℝ) * max a b + ((k / 2 : ℕ) : ℝ) * min a b := by
  have ht_nb : (⊤ : SimpleGraph Bool).neighborFinset true = {false} := by ext x; cases x <;> simp
  have hf_nb : (⊤ : SimpleGraph Bool).neighborFinset false = {true} := by ext x; cases x <;> simp
  by_cases hab : b ≤ a
  · let c : Bool → ℕ := fun v => if v then (k + 1) / 2 else k / 2
    have hfeas : IsFeasibleCount (⊤ : SimpleGraph Bool) c := fun v => by
      cases v <;> simp [c, ht_nb, hf_nb] <;> omega
    rcases (validSeq_iff_feasible (⊤ : SimpleGraph Bool) c).mpr hfeas with ⟨s, hv, hcnt⟩
    refine ⟨s, hv, ?_, ?_⟩
    · rw [list_length_eq_sum_count, Fintype.sum_bool, hcnt, hcnt]; simp [c]; omega
    · rw [list_sum_map_eq_sum_count, Fintype.sum_bool, hcnt, hcnt, max_eq_left hab, min_eq_right hab]
      simp [c, weight]
  · push Not at hab
    let c : Bool → ℕ := fun v => if v then k / 2 else (k + 1) / 2
    have hfeas : IsFeasibleCount (⊤ : SimpleGraph Bool) c := fun v => by
      cases v <;> simp [c, ht_nb, hf_nb] <;> omega
    rcases (validSeq_iff_feasible (⊤ : SimpleGraph Bool) c).mpr hfeas with ⟨s, hv, hcnt⟩
    refine ⟨s, hv, ?_, ?_⟩
    · rw [list_length_eq_sum_count, Fintype.sum_bool, hcnt, hcnt]; simp [c]; omega
    · rw [list_sum_map_eq_sum_count, Fintype.sum_bool, hcnt, hcnt, max_eq_right hab.le, min_eq_left hab.le]
      simp [c, weight]; ring

end MO138287C2

theorem OMA.solution : type_of% @OMA.S_mo_138287_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ G _ c
    exact MO138287C2.validSeq_iff_feasible G c
  · intro V _ _ G _ w k hk
    refine ⟨?_, ?_⟩
    · intro M
      constructor
      · intro hM c hsum hfeas
        rcases (MO138287C2.validSeq_iff_feasible G c).mpr hfeas with ⟨s, hv, hcnt⟩
        have hlen : s.length = k := by
          rw [MO138287C2.list_length_eq_sum_count]
          simpa only [hcnt] using hsum
        have hs := hM s hv hlen
        rwa [MO138287C2.list_sum_map_eq_sum_count, show (∑ v : V, (s.count v : ℝ) * w v) =
          ∑ v : V, (c v : ℝ) * w v from Finset.sum_congr rfl fun v _ => by rw [hcnt]] at hs
      · intro hM s hv hlen
        rw [MO138287C2.list_sum_map_eq_sum_count]
        exact hM (fun v => s.count v)
          (by rw [← MO138287C2.list_length_eq_sum_count]; exact hlen)
          (MO138287C2.validSeq_necessary G s hv)
    · rintro ⟨c0, hc0_sum, hc0_feas⟩
      classical
      let F : Finset (V → Fin (k + 1)) := Finset.univ.filter fun f =>
        (∑ v : V, (f v).val) = k ∧ OMA.S_mo_138287_c2.IsFeasibleCount G (fun v => (f v).val)
      have hFne : F.Nonempty := by
        refine ⟨fun v => ⟨c0 v, by
          have : c0 v ≤ ∑ u : V, c0 u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
          omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0_sum, hc0_feas⟩⟩
      let score (f : V → Fin (k + 1)) : ℝ := (∑ v : V, ((f v).val : ℝ) * w v) / (k : ℝ)
      rcases Finset.exists_max_image F score hFne with ⟨fmax, hfmax, hmax⟩
      rcases (Finset.mem_filter.mp hfmax).2 with ⟨hfsum, hffeas⟩
      rcases (MO138287C2.validSeq_iff_feasible G (fun v => (fmax v).val)).mpr hffeas with ⟨s, hvs, hcnts⟩
      refine ⟨s, hvs, by rw [MO138287C2.list_length_eq_sum_count]; simpa only [hcnts] using hfsum, ?_⟩
      intro t hvt hlent
      have htsum : (∑ v : V, t.count v) = k := by
        rw [← MO138287C2.list_length_eq_sum_count]; exact hlent
      let ft : V → Fin (k + 1) := fun v => ⟨t.count v, by
        have : t.count v ≤ ∑ u : V, t.count u :=
          Finset.single_le_sum (f := fun u => t.count u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        omega⟩
      have hft : ft ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htsum, MO138287C2.validSeq_necessary G t hvt⟩
      have hle := hmax ft hft
      rw [MO138287C2.list_sum_map_eq_sum_count, MO138287C2.list_sum_map_eq_sum_count]
      simpa only [score, ft, hcnts] using hle
  · intro V _ _ G _ w y lam k hk hy hdual s hv hlen
    have hfeas := MO138287C2.validSeq_necessary G s hv
    have hsum_c : (∑ v : V, (s.count v : ℝ)) = (k : ℝ) := by
      exact_mod_cast ((MO138287C2.list_length_eq_sum_count s).symm.trans hlen)
    have hstep1 : ∑ v : V, (s.count v : ℝ) * (w v + ∑ u ∈ G.neighborFinset v, y u) ≤
        ∑ v : V, (s.count v : ℝ) * (lam + y v) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hdual v) (Nat.cast_nonneg _)
    have hswap : ∑ v : V, (s.count v : ℝ) * (∑ u ∈ G.neighborFinset v, y u) =
        ∑ u : V, y u * (∑ v ∈ G.neighborFinset u, (s.count v : ℝ)) := by
      simp_rw [Finset.mul_sum]
      calc ∑ v : V, ∑ u ∈ G.neighborFinset v, (s.count v : ℝ) * y u
          = ∑ v : V, ∑ u : V, if G.Adj v u then (s.count v : ℝ) * y u else 0 :=
            Finset.sum_congr rfl fun v _ => by
              rw [← Finset.sum_filter]; congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
        _ = ∑ u : V, ∑ v : V, if G.Adj v u then (s.count v : ℝ) * y u else 0 := Finset.sum_comm
        _ = ∑ u : V, ∑ v ∈ G.neighborFinset u, y u * (s.count v : ℝ) :=
            Finset.sum_congr rfl fun u _ => by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr (by ext v; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm])
                (fun _ _ => mul_comm _ _)
    have hstep2 : ∑ u : V, y u * ((s.count u : ℝ) - ∑ v ∈ G.neighborFinset u, (s.count v : ℝ)) ≤
        ∑ u : V, y u :=
      Finset.sum_le_sum fun u _ => by
        have hfu : (s.count u : ℝ) ≤ 1 + ∑ v ∈ G.neighborFinset u, (s.count v : ℝ) := by
          exact_mod_cast hfeas u
        have hdiff : (s.count u : ℝ) - ∑ v ∈ G.neighborFinset u, (s.count v : ℝ) ≤ 1 := by linarith
        simpa [mul_one] using mul_le_mul_of_nonneg_left hdiff (hy u)
    have htot : (s.map w).sum ≤ lam * (k : ℝ) + ∑ v : V, y v := by
      rw [MO138287C2.list_sum_map_eq_sum_count]
      have hlhs : ∑ v : V, (s.count v : ℝ) * (w v + ∑ u ∈ G.neighborFinset v, y u) =
          (∑ v : V, (s.count v : ℝ) * w v) + ∑ u : V, y u * (∑ v ∈ G.neighborFinset u, (s.count v : ℝ)) := by
        simp_rw [mul_add]; rw [Finset.sum_add_distrib, hswap]
      have hrhs : ∑ v : V, (s.count v : ℝ) * (lam + y v) =
          lam * (k : ℝ) + ∑ u : V, y u * (s.count u : ℝ) := by
        simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_c, mul_comm (k : ℝ) lam]
        congr 1; exact Finset.sum_congr rfl fun u _ => mul_comm _ _
      have hdiff_eq : (∑ u : V, y u * (s.count u : ℝ)) -
          ∑ u : V, y u * (∑ v ∈ G.neighborFinset u, (s.count v : ℝ)) =
          ∑ u : V, y u * ((s.count u : ℝ) - ∑ v ∈ G.neighborFinset u, (s.count v : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      linarith
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [div_le_iff₀ hkpos]
    have hmul : (lam + (∑ v : V, y v) / (k : ℝ)) * (k : ℝ) = lam * (k : ℝ) + ∑ v : V, y v := by
      field_simp [hkpos.ne']
    linarith
  · intro a b k hk
    exact ⟨MO138287C2.k2_upper a b k hk, MO138287C2.k2_attained a b k hk⟩
  · intro a b u v w huv hvw
    cases u <;> cases v <;> cases w <;>
      first
      | contradiction
      | (simp only [OMA.S_mo_138287_c2.weight, Bool.false_eq_true, ↓reduceIte]
         linarith [le_max_left (2 * a + b) (a + 2 * b), le_max_right (2 * a + b) (a + 2 * b)])

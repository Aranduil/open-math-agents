import OMAReductions.R_sync_aperiodic_strong_n_1_R2_H2_R1_H1_R1

-- Step sync-aperiodic-strong-n-1.R2.H2.R1.H1.R1.H1
-- Credit: @JonRad2001
-- Related reductions: 353562 (components) and 398260 (reserve).

/-!
# A short reset from retractions onto pairs in one letter image

For one letter a, suppose every pair of points of its image
can be fixed while any third point is sent to one of the two.
In a strongly connected aperiodic automaton this suffices for n - 1.

Pass to the quotient by a minimal nontrivial stable equivalence. Unless
a collapses each block, a pair in one block induces a partial order.
Its restriction to the letter image in each block is a chain. A count
of extremal points pays for lifting the quotient reset.

The last theorem derives the pair condition from the reserve in H1.
-/

namespace ImagePair

open Finset OMA.S_sync_aperiodic_strong_n_1
open OMA.R_sync_aperiodic_strong_n_1_R2 (act_append no_swap shortest_path_len_le)
variable {n k c : ℕ}

/-- Find a maximal element above a prescribed point. -/
lemma extremum (R : Fin n → Fin n → Prop) (rr : ∀ x, R x x)
    (anti : ∀ x y, R x y → R y x → x = y) (tr : ∀ x y z, R x y → R y z → R x z)
    (P : Fin n → Prop) (x) (hx : P x) :
    ∃ y, P y ∧ R x y ∧ ∀ z, P z → R y z → z = y := by
  obtain ⟨y, ⟨py, le⟩, m⟩ := Set.Finite.exists_maximalFor (fun y => {j | R j y})
    {z | P z ∧ R x z} (Set.toFinite _) ⟨x, hx, rr x⟩
  exact ⟨y, py, le, fun z pz yz => anti _ _
    (m ⟨pz, tr _ _ _ le yz⟩ (fun _ h => tr _ _ _ h yz) (rr z)) yz⟩

/-- Every block contains an extremal point. Equality forces a greatest element in every block. -/
lemma extrema_count (π : Fin n → Fin c) (onto : Function.Surjective π)
    (R : Fin n → Fin n → Prop) (rr : ∀ x, R x x)
    (anti : ∀ x y, R x y → R y x → x = y) (tr : ∀ x y z, R x y → R y z → R x z)
    (same : ∀ x y, R x y → π x = π y) :
    ∃ T : Finset (Fin n), c ≤ T.card ∧ (∀ t ∈ T, ∀ y, R t y → y = t) ∧
      (T.card ≤ c → ∀ i, ∃ t, ∀ x, π x = i → R x t) := by
  classical
  let T := univ.filter fun t => ∀ y, R t y → y = t
  have above (x) : ∃ t ∈ T, R x t := by
    obtain ⟨t, -, le, hi⟩ := extremum R rr anti tr (fun _ => True) x trivial
    exact ⟨t, mem_filter.mpr ⟨mem_univ _, fun y => hi y trivial⟩, le⟩
  have surj : Set.SurjOn π T (univ : Finset (Fin c)) := fun i _ => by
    obtain ⟨x, rfl⟩ := onto i
    obtain ⟨t, ht, xt⟩ := above x
    exact ⟨t, ht, (same _ _ xt).symm⟩
  refine ⟨T, by simpa using card_le_card_of_surjOn π surj,
    fun _ h => (mem_filter.mp h).2, fun small i => ?_⟩
  obtain ⟨t, ht, rfl⟩ := surj (mem_univ i)
  refine ⟨t, fun x hx => ?_⟩
  obtain ⟨u, hu, xu⟩ := above x
  rwa [← injOn_of_surjOn_of_card_le π (fun _ _ => mem_univ _) surj (by simpa) hu ht
    ((same _ _ xu).symm.trans hx)]

/-- Retractions onto pairs in one letter image suffice. -/
theorem short_reset (d : Aut n k) (hn : 1 ≤ n) (hs : Strong d) (ha : Aperiodic d) (a : Fin k)
    (rt : ∀ i j, ∃ t, act d t (d i a) = d i a ∧ act d t (d j a) = d j a ∧
      ∀ z, act d t z = d i a ∨ act d t z = d j a) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset d w := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n = 1
    · subst n
      exact ⟨[], by simp, 0, fun _ => Subsingleton.elim _ _⟩
    obtain ⟨E, -, ⟨he, se, x₀, y₀, e₀, d₀⟩, minimal⟩ :=
      Finite.exists_le_minimal (a := ⊤) (p := fun E : Fin n → Fin n → Prop => Equivalence E ∧
          (∀ w x y, E x y → E (act d w x) (act d w y)) ∧ ∃ x y, E x y ∧ x ≠ y)
        ⟨⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩, fun _ _ _ _ => trivial,
          ⟨0, hn⟩, ⟨1, by omega⟩, trivial, by simp⟩
    let π x := Fintype.equivFin _ (Quotient.mk ⟨E, he⟩ x)
    have classes (x y) : π x = π y ↔ E x y := (Equiv.apply_eq_iff_eq _).trans Quotient.eq
    have onto : Function.Surjective π := (Equiv.surjective _).comp Quotient.mk_surjective
    have less := Fintype.card_lt_of_surjective_not_injective π onto
      fun h => d₀ (h ((classes _ _).mpr e₀))
    simp only [Fintype.card_fin] at less
    choose r hr using id onto
    let e : Aut _ k := fun i b => π (d (r i) b)
    have run (w x) : π (act d w x) = act e w (π x) :=
      (List.foldl_hom π fun x b => (classes _ _).mpr (se [b] _ _ ((classes _ _).mp (hr _)))).symm
    obtain ⟨u, cost, i, one⟩ := ih _ less e (Fin.pos (π ⟨0, hn⟩))
      (fun i j => by
        obtain ⟨w, hw⟩ := hs (r i) (r j)
        exact ⟨w, by rw [← hr i, ← run, hw, hr]⟩)
      (fun w => by
        obtain ⟨m, hm⟩ := ha w
        have h : Function.Semiconj π (act d w) (act e w) := run w
        refine ⟨m, onto.injective_comp_right ?_⟩
        simp only [← (h.iterate_right _).comp_eq, hm])
      (fun i j => by
        obtain ⟨t, tx, ty, all⟩ := rt (r i) (r j)
        refine ⟨t, (run t _).symm.trans (congrArg π tx),
          (run t _).symm.trans (congrArg π ty), fun z => ?_⟩
        rw [← hr z, ← run]
        exact (all _).imp (congrArg π) (congrArg π))
    have landed (x) : π (act d u x) = i := (run u x).trans (one _)
    have := i.pos
    by_cases diff : ∃ x y, E x y ∧ d x a ≠ d y a
    swap
    · push Not at diff
      refine ⟨u ++ [a], by simp; omega, d (r i) a, fun y => ?_⟩
      rw [act_append]
      exact diff _ _ ((classes _ _).mp ((landed y).trans (hr i).symm))
    obtain ⟨x, y, hxy, ne⟩ := diff
    have pq : E (d x a) (d y a) := se [a] _ _ hxy
    let R x' y' := E x' y' ∧ ∀ w, act d w x' = d y a → act d w y' ≠ d x a
    have rr (x) : R x x := ⟨he.refl _, fun _ g h => ne (h.symm.trans g)⟩
    have stable (v x y) (h : R x y) : R (act d v x) (act d v y) :=
      ⟨se v _ _ h.1, fun w f g => h.2 (v ++ w) (by rwa [act_append]) (by rwa [act_append])⟩
    have rp : R (d x a) (d y a) := ⟨pq, fun w u v => ne (no_swap ha w _ _ u v)⟩
    have trans (x' y' z) (h : R x' y') (g : R y' z) : R x' z := by
      refine ⟨he.trans h.1 g.1, fun w xq zp => ?_⟩
      obtain ⟨t, tp, tq, all⟩ := rt x y
      rcases all (act d w y') with l | l
      · exact h.2 (w ++ t) (by rw [act_append, xq, tq]) (by rwa [act_append])
      · exact g.2 (w ++ t) (by rwa [act_append]) (by rw [act_append, zp, tp])
    have anti (x' y') (h : R x' y') (g : R y' x') : x' = y' := by
      by_contra ne'
      exact (@minimal (fun i j => R i j ∧ R j i)
        ⟨⟨fun _ => ⟨rr _, rr _⟩, fun f => ⟨f.2, f.1⟩,
          fun f u => ⟨trans _ _ _ f.1 u.1, trans _ _ _ u.2 f.2⟩⟩,
          fun v _ _ f => ⟨stable v _ _ f.1, stable v _ _ f.2⟩, x', y', ⟨h, g⟩, ne'⟩
        (fun _ _ f => f.1.1) _ _ pq).2.2 [] rfl rfl
    have chain (x' y') (g : E (d x' a) (d y' a)) :
        R (d x' a) (d y' a) ∨ R (d y' a) (d x' a) := by
      by_cases same : d x' a = d y' a
      · rw [same]
        exact .inl (rr _)
      obtain ⟨t, tx, ty, all⟩ := rt x' y'
      have sep : ∃ v, act d t (act d v (d x a)) ≠ act d t (act d v (d y a)) := by
        by_contra! h
        have := @minimal (fun i j => E i j ∧ ∀ v, act d t (act d v i) = act d t (act d v j))
          ⟨⟨fun i => ⟨he.refl i, fun _ => rfl⟩, fun f => ⟨he.symm f.1, fun v => (f.2 v).symm⟩,
              fun f g => ⟨he.trans f.1 g.1, fun v => (f.2 v).trans (g.2 v)⟩⟩,
            fun u _ _ f => ⟨se u _ _ f.1, fun v => by simpa only [act_append] using f.2 (u ++ v)⟩,
            _, _, ⟨pq, h⟩, ne⟩ (fun _ _ f => f.1) _ _ g
        exact same (tx.symm.trans ((this.2 []).trans ty))
      obtain ⟨v, hv⟩ := sep
      have h := stable t _ _ (stable v _ _ rp)
      rcases all (act d v (d x a)) with f | f <;>
        rcases all (act d v (d y a)) with g | g <;> grind
    have same (x y) (h : R x y) : π x = π y := (classes _ _).mpr h.1
    have ra (x y) (h : R y x) (g : R x y) : x = y := anti _ _ g h
    have rtr (x y z) (h : R y x) (g : R z y) : R z x := trans _ _ _ g h
    obtain ⟨T, num, maximal, top⟩ := extrema_count π onto R rr anti trans same
    by_cases few : T.card ≤ Fintype.card (Quotient ⟨E, he⟩)
    · obtain ⟨g, good⟩ := top few i
      obtain ⟨S, lower, least, -⟩ := extrema_count π onto (flip R) rr ra rtr
        fun x y h => (same y x h).symm
      obtain ⟨v, hv, hit⟩ := shortest_path_len_le hs g S (card_pos.mp (by omega))
      refine ⟨u ++ v, by simp; omega, act d v g, fun x => ?_⟩
      rw [act_append]
      exact least _ hit _ (stable v _ _ (good _ (landed x)))
    obtain ⟨_, ⟨z, hz, rfl⟩, -, minl⟩ := extremum (flip R) rr ra rtr
      (fun y => ∃ z, π z = i ∧ d z a = y) _ ⟨r i, hr i, rfl⟩
    have below (t) (ht : π t = i) : R (d z a) (d t a) :=
      (chain z t (se [a] _ _ ((classes _ _).mp (hz.trans ht.symm)))).elim id
        fun h => minl _ ⟨t, ht, rfl⟩ h ▸ rr _
    obtain ⟨v, hv, hit⟩ := shortest_path_len_le hs (d z a) T (card_pos.mp (by omega))
    refine ⟨u ++ a :: v, by simp; omega, act d v (d z a), fun y => ?_⟩
    rw [act_append]
    exact maximal _ hit _ (stable v _ _ (below _ (landed y)))

end ImagePair

open Finset OMA.S_sync_aperiodic_strong_n_1 in
theorem OMA.solution : OMA.R_sync_aperiodic_strong_n_1_R2_H2_R1_H1_R1.H1 := by
  intro n k δ hn hs ha _ _ _ _ idem _ ⟨a, reserve⟩ _ _
  refine ImagePair.short_reset δ hn hs ha a fun i j => ?_
  have fx := idem a i
  have fy := idem a j
  generalize δ i a = x, δ j a = y at fx fy ⊢
  obtain ⟨S, sub, ⟨w, wx, wy, ok⟩, max⟩ := Finite.exists_le_maximal
    (a := ({x, y} : Finset (Fin n))) (p := fun S => ∃ w, act δ w x = x ∧ act δ w y = y ∧
      ∀ z ∈ S, δ z a = z ∨ (∃ t ∉ S, ∃ c, δ t c = z) → act δ w z = x ∨ act δ w z = y)
    ⟨[], rfl, rfl, by simp [act]⟩
  have hx : x ∈ S := sub (by simp)
  have hy : y ∈ S := sub (by simp)
  have full (z) : z ∈ S := by
    by_contra outside
    obtain ⟨u, b, hu, into, fix⟩ := reserve S ⟨x, hx⟩ ⟨z, outside⟩
    refine hu (max ⟨b :: w, (congrArg (act δ w) (fix x hx (.inl fx))).trans wx,
      (congrArg (act δ w) (fix y hy (.inl fy))).trans wy, fun z hz live => ?_⟩
      (subset_insert u S) (mem_insert_self _ _))
    change act δ w (δ z b) = x ∨ act δ w (δ z b) = y
    rcases mem_insert.mp hz with rfl | old
    · exact ok _ into (.inr ⟨_, hu, b, rfl⟩)
    replace live := live.imp_right (Exists.imp fun _ => And.imp_left (mt mem_insert_of_mem))
    rw [fix z old live]
    exact ok z old live
  exact ⟨a :: w, (congrArg (act δ w) fx).trans wx, (congrArg (act δ w) fy).trans wy,
    fun z => ok _ (full _) (.inl (idem a z))⟩

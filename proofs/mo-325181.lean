import OMAStatements.S_mo_325181

-- Source: https://mathoverflow.net/questions/325181
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/mo-325181.lean

namespace OMA.P325181

open OMA.S_mo_325181 Finset

variable {A : Type} [AddCommGroup A] {N : ℕ} {K : Set (Finset (Fin N))} {s : Finset (Fin N)} {i j : Fin N}
  {f : Finset (Fin N) → A} {L : Set (Finset (Fin (N + 1)))}

/-! ### The full simplex -/

/-- The coboundary without a condition on the simplices. -/
noncomputable def dd (f : Finset (Fin N) → A) (s : Finset (Fin N)) : A := ∑ i ∈ s, sg i s • f (s.erase i)

theorem d_mem (h : s ∈ K) : d K A f s = dd f s := if_pos h

theorem d_not_mem (h : s ∉ K) : d K A f s = 0 := if_neg h

theorem sg_erase_gt (h : i < j) : sg i (s.erase j) = sg i s := by
  unfold sg
  rw [filter_erase, erase_eq_of_notMem]
  simp [h.le]

theorem sg_erase_lt (h : i < j) (hi : i ∈ s) : sg j (s.erase i) = -sg j s := by
  unfold sg
  rw [filter_erase, ← card_erase_add_one (mem_filter.2 ⟨hi, h⟩), pow_succ]
  ring

theorem sg_pair (hi : i ∈ s) (hj : j ∈ s) (h : i ≠ j) :
    sg i s * sg j (s.erase i) + sg j s * sg i (s.erase j) = 0 := by
  rcases h.lt_or_gt with h | h <;> simp only [sg_erase_gt, sg_erase_lt, *] <;> ring

theorem dd_dd : dd (dd f) s = 0 := by
  unfold dd
  simp only [smul_sum, smul_smul]
  rw [sum_sigma']
  refine sum_involution (fun q _ => ⟨q.2, q.1⟩) ?_ ?_ ?_ fun _ _ => rfl <;> rintro ⟨i, j⟩ h <;>
    simp only [mem_sigma, mem_erase] at h ⊢
  · rw [erase_right_comm, ← add_smul, sg_pair h.1 h.2.2 h.2.1.symm, zero_smul]
  · simp [h.2.1]
  · exact ⟨h.2.2, h.2.1.symm, h.1⟩

theorem d_dd : d K A (dd f) = 0 :=
  funext fun s => (em (s ∈ K)).elim (fun h => (d_mem h).trans dd_dd) d_not_mem

/-- A cochain supported in one degree has a coboundary supported in the next degree. -/
theorem dd_card {c : ℕ} (hf : ∀ t : Finset (Fin N), t.card ≠ c → f t = 0) (hs : s.card ≠ c + 1) : dd f s = 0 :=
  sum_eq_zero fun i hi => by
    rw [hf (s.erase i) fun h => hs (h ▸ card_erase_add_one hi).symm, smul_zero]

/-- The boundary of the missing simplex. -/
noncomputable def topf : (Finset (Fin N) → A) →+ A :=
  AddMonoidHom.mk' (dd · univ) fun f g => by simp [dd, sum_add_distrib]

theorem topf_eq : topf f = dd f univ := rfl

theorem subsOf {k : ℕ} (h : ∀ f ∈ Z K A k, f ∈ (Coch K A k).map (d K A)) : Subsingleton (Coh K A k) :=
  ⟨fun x y => QuotientAddGroup.induction_on x fun a => QuotientAddGroup.induction_on y fun b =>
    QuotientAddGroup.eq.2 (h _ (-a + b).2)⟩

theorem equivOf {k : ℕ} (φ : (Finset (Fin N) → A) →+ A)
    (h1 : ∀ f ∈ Z K A k, (φ f = 0 ↔ f ∈ (Coch K A k).map (d K A))) (h2 : ∀ a, ∃ f ∈ Z K A k, φ f = a) :
    Nonempty (Coh K A k ≃+ A) :=
  ⟨QuotientAddGroup.liftEquiv _ (φ := φ.comp (Z K A k).subtype) (fun a => (h2 a).elim fun f h => ⟨⟨f, h.1⟩, h.2⟩)
    (AddSubgroup.ext fun f => (h1 f.1 f.2).symm)⟩

/-- The cone with vertex `0`. -/
def hh (f : Finset (Fin (N + 1)) → A) (s : Finset (Fin (N + 1))) : A := if 0 ∈ s then 0 else f (insert 0 s)

theorem sg_zero (s : Finset (Fin (N + 1))) : sg 0 s = 1 := by simp [sg]

theorem sg_insert {s : Finset (Fin (N + 1))} (h0 : 0 ∉ s) {i : Fin (N + 1)} (hi : i ∈ s) :
    sg i (insert 0 s) = -sg i s := by
  have h := sg_erase_lt (Fin.pos_iff_ne_zero.2 (hi.ne_of_notMem h0)) (mem_insert_self 0 s)
  rw [erase_insert h0] at h
  rw [h, neg_neg]

theorem homot (f : Finset (Fin (N + 1)) → A) (s : Finset (Fin (N + 1))) :
    dd (hh f) s + hh (dd f) s = f s := by
  simp only [dd, hh]
  split_ifs with h0
  · rw [add_zero, sum_eq_single_of_mem 0 h0, sg_zero, if_neg (notMem_erase _ _),
      insert_erase h0, one_smul]
    intro i _ hi
    simp [h0, hi.symm]
  · rw [sum_insert h0, sg_zero, one_smul, erase_insert h0, add_left_comm,
      ← sum_add_distrib, sum_eq_zero, add_zero]
    intro i hi
    rw [if_neg fun h => h0 (mem_of_mem_erase h), sg_insert h0 hi,
      erase_insert_of_ne (hi.ne_of_notMem h0).symm, neg_smul, add_neg_cancel]

/-- The cone argument in all degrees. The two conditions control its support and the
coboundary on missing faces. At degree zero the cone must vanish at the empty face. -/
theorem exactOf {k : ℕ} {f : Finset (Fin (N + 1)) → A} (hf : f ∈ Z L A k)
    (face : ∀ s : Finset (Fin (N + 1)), s.card = k → 0 ∉ s → s ∈ L ∨ f (insert 0 s) = 0)
    (outside : ∀ s : Finset (Fin (N + 1)), s.card = k + 2 → s ∉ L → dd f s = 0) :
    f ∈ (Coch L A k).map (d L A) := by
  refine ⟨hh f, fun s hs => ?_, funext fun s => ?_⟩
  · unfold hh
    split_ifs with h0
    · rfl
    by_cases hc : s.card = k
    · exact (face s hc h0).resolve_left fun h => hs ⟨h, hc⟩
    exact hf.1 _ fun h => hc (by simpa [card_insert_of_notMem h0] using h.2)
  · by_cases h : s ∈ L
    · rw [d_mem h, ← homot f s, left_eq_add]
      unfold hh
      split_ifs with h0
      · rfl
      by_cases h' : insert 0 s ∈ L
      · rw [← d_mem h', AddMonoidHom.mem_ker.1 hf.2]
        rfl
      · by_cases hc : (insert 0 s).card = k + 2
        · exact outside _ hc h'
        exact dd_card (c := k + 1) (fun t ht => hf.1 t fun h => ht h.2) hc
    · rw [d_not_mem h, hf.1 s fun h2 => h h2.1]

/-- Degree zero. -/
theorem cohZero (hK1 : ∀ s ∈ L, s.Nonempty) {k : ℕ}
    (hK3 : ∀ s : Finset (Fin (N + 1)), s.card = 1 ∨ s.card = 2 → s ∈ L) (hk : k = 0) : Nonempty (Coh L A k ≃+ A) := by
  subst hk
  refine equivOf (Pi.evalAddMonoidHom _ {0}) (fun f hf => ⟨fun h0 => ?_, fun h => ?_⟩) fun a =>
    ⟨dd (Pi.single ∅ a), ⟨fun s hs => dd_card (fun t ht => Pi.single_eq_of_ne (card_ne_zero.1 ht).ne_empty _)
      fun h => hs ⟨hK3 s (Or.inl h), h⟩, AddMonoidHom.mem_ker.2 d_dd⟩, by simp [dd, sg_zero]⟩
  · refine exactOf hf (fun s hs _ => Or.inr ?_) fun s hs h => (h (hK3 s (.inr hs))).elim
    rw [card_eq_zero.1 hs, insert_empty]
    exact h0
  · obtain ⟨g, hg, rfl⟩ := h
    rw [show g = 0 from funext fun s => hg s fun h => (hK1 s h.1).ne_empty (card_eq_zero.1 h.2), map_zero]
    rfl

/-! ### Spheres -/

theorem card_ue {m : ℕ} (i : Fin (m + 2)) : (univ.erase i).card = m + 1 := by
  rw [card_erase_of_mem (mem_univ i), card_fin]
  rfl

theorem sphE {m : ℕ} (i : Fin (m + 2)) : univ.erase i ∈ sphere m :=
  ⟨card_pos.1 (by rw [card_ue]; omega), erase_ne_self.2 (mem_univ i)⟩

/-- The only possible obstruction in positive degree is the missing simplex. -/
theorem sphExact {m k : ℕ} (hk : 1 ≤ k) {f : Finset (Fin (m + 2)) → A} (hf : f ∈ Z (sphere m) A k)
    (ht : k = m → topf f = 0) : f ∈ (Coch (sphere m) A k).map (d (sphere m) A) := by
  refine exactOf hf (fun s hs h0 => Or.inl ⟨card_pos.1 (by omega),
    fun hu => h0 (hu ▸ mem_univ _)⟩) fun s hs h => ?_
  have hu : s = univ := of_not_not fun hu => h ⟨card_pos.1 (by omega), hu⟩
  subst s
  rw [card_fin] at hs
  exact ht (by omega)

theorem sphMid (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≠ m) : Subsingleton (Coh (sphere m) A k) :=
  subsOf fun _ hf => sphExact hk hf fun h => (hkm h).elim

theorem sphTop (m k : ℕ) (hm : 1 ≤ m) (hk : k = m) : Nonempty (Coh (sphere m) A k ≃+ A) := by
  subst hk
  refine equivOf topf (fun f hf => ⟨fun h0 => sphExact hm hf (fun _ => h0), fun h => ?_⟩)
    fun a => ⟨fun s => if s = univ.erase 0 then a else 0,
      ⟨fun s hs => if_neg (by rintro rfl; exact hs ⟨sphE 0, card_ue 0⟩), AddMonoidHom.mem_ker.2 (funext fun s =>
        (em (s ∈ sphere k)).elim (fun h => (d_mem h).trans (dd_card (c := k + 1) (fun t ht => if_neg (by rintro rfl; exact ht (card_ue 0)))
          fun hc => h.2 ((card_eq_iff_eq_univ _).1 (by simp [hc])))) d_not_mem)⟩, ?_⟩
  · obtain ⟨g, -, rfl⟩ := h
    rw [topf_eq, ← dd_dd (f := g) (s := univ)]
    exact sum_congr rfl fun i _ => by rw [d_mem (sphE i)]
  · rw [topf_eq, dd, Fintype.sum_eq_single (0 : Fin (k + 2)), sg_zero, one_smul]
    · exact if_pos rfl
    intro i hi
    rw [if_neg ((erase_inj _ (mem_univ _)).not.2 hi), smul_zero]

end OMA.P325181

open OMA.P325181 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_325181.main := by
  intro A _
  exact ⟨fun m n i hi => ⟨fun h => cohZero (fun _ h => h) (fun s h => card_pos.1 (by omega)) (by omega),
       fun h => subsOf fun _ hf => exactOf hf
         (fun _ hs _ => Or.inl (card_pos.1 (by omega))) fun _ hs h => (h (card_pos.1 (by omega))).elim⟩,
    fun m n i hm hi => ⟨fun h => h.elim (fun h => cohZero (fun _ h => h.1)
      (fun s h => ⟨card_pos.1 (by omega), fun hu => by rw [hu, card_fin] at h; omega⟩) (by omega))
      fun h => sphTop m _ hm (by omega), fun h1 h2 => sphMid m _ (by omega) (by omega)⟩,
    fun _ m n hm hn => ⟨fun h => of_not_not fun hmn =>
      not_subsingleton _ (sphMid (A := A) m (n - 0) hn (Ne.symm hmn)),
      fun h => (sphTop m _ hm h.symm).some.toEquiv.nontrivial⟩⟩

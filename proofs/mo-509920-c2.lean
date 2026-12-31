import OMAStatements.S_mo_509920_c2

open scoped BigOperators

private theorem blocks (n : ℕ) (hn : 0 < n) (m : ℕ) (A : Finset ℕ)
    (hm : A.card = m) (ha : ∀ k ∈ A, 2 ≤ k) (hs : ∑ k ∈ A, Nat.fib k = n) :
    ∃ g : ℕ → Fin (Nat.zeckendorf n).length, ∀ i,
      ∑ k ∈ A.filter (fun k => g k = i), Nat.fib k =
        Nat.fib ((Nat.zeckendorf n).get i) := by
  classical
  induction m using Nat.strong_induction_on generalizing A with
  | h m ih =>
    by_cases h : ∃ a ∈ A, a + 1 ∈ A
    · let P := A.filter (fun a => a + 1 ∈ A)
      have hP : P.Nonempty := by
        obtain ⟨a, ha, hb⟩ := h
        exact ⟨a, Finset.mem_filter.mpr ⟨ha, hb⟩⟩
      let a := P.max' hP
      have hap : a ∈ P := Finset.max'_mem _ _
      have haa : a ∈ A := (Finset.mem_filter.mp hap).1
      have hba : a + 1 ∈ A := (Finset.mem_filter.mp hap).2
      have hca : a + 2 ∉ A := by
        intro hc
        have hh : a + 1 ∈ P := Finset.mem_filter.mpr ⟨hba, hc⟩
        have := Finset.le_max' P (a + 1) hh
        change a + 1 ≤ a at this
        omega
      let U := (A.erase a).erase (a + 1)
      have hau : a ∉ U := by simp [U]
      have hbu : a + 1 ∉ U := by simp [U]
      have hcu : a + 2 ∉ U := by simp [U, hca]
      have hsub : U ⊆ A := by
        intro k hk
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
      have hbi : a + 1 ∈ A.erase a := by simp [hba]
      have hA : insert a (insert (a + 1) U) = A := by
        rw [Finset.insert_erase hbi, Finset.insert_erase haa]
      have hahi : a ∉ insert (a + 1) U := by
        simp [hau, show a ≠ a + 1 by omega]
      let T := insert (a + 2) U
      have ht : T.card < m := by
        rw [← hm, ← hA, Finset.card_insert_of_notMem hahi,
          Finset.card_insert_of_notMem hbu]
        rw [show T.card = U.card + 1 from Finset.card_insert_of_notMem hcu]
        omega
      have ht2 : ∀ k ∈ T, 2 ≤ k := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · omega
        · exact ha _ (hsub hk)
      have hf : Nat.fib (a + 2) = Nat.fib a + Nat.fib (a + 1) := Nat.fib_add_two
      have hts : ∑ k ∈ T, Nat.fib k = n := by
        rw [← hs, ← hA, Finset.sum_insert hahi, Finset.sum_insert hbu]
        rw [show T = insert (a + 2) U from rfl, Finset.sum_insert hcu, hf]
        ac_rfl
      obtain ⟨g, hg⟩ := ih _ ht T rfl ht2 hts
      let f (k : ℕ) := if k = a ∨ k = a + 1 then g (a + 2) else g k
      have hu (i : Fin (Nat.zeckendorf n).length) :
          U.filter (fun k => f k = i) = U.filter (fun k => g k = i) := by
        ext k
        simp only [Finset.mem_filter]
        apply and_congr_right
        intro hk
        have hka : k ≠ a := fun e => hau (e ▸ hk)
        have hkb : k ≠ a + 1 := fun e => hbu (e ▸ hk)
        simp [f, hka, hkb]
      refine ⟨f, fun i => ?_⟩
      rw [← hg i, ← hA]
      change _ = ∑ k ∈ (insert (a + 2) U).filter (fun k => g k = i), Nat.fib k
      simp only [Finset.filter_insert]
      have hb' : a + 1 ∉ U.filter (fun k => g k = i) := by simp [hbu]
      have hc' : a + 2 ∉ U.filter (fun k => g k = i) := by simp [hcu]
      have ha' : a ∉ insert (a + 1) (U.filter (fun k => g k = i)) := by
        simp [hau, show a ≠ a + 1 by omega]
      simp only [f, true_or, or_true, if_true]
      rw [hu]
      by_cases hi : g (a + 2) = i
      · simp only [hi, if_true, Finset.sum_insert ha', Finset.sum_insert hb',
          Finset.sum_insert hc', hf]
        ac_rfl
      · simp [hi]
    · let L := A.sort (· ≥ ·)
      have hmem (k : ℕ) : k ∈ L ↔ k ∈ A := by simp [L]
      have hsort : L.Pairwise (fun a b => b ≤ a) := by
        exact Finset.pairwise_sort _ _
      have hnd : L.Nodup := Finset.sort_nodup _ _
      have hgap : L.Pairwise (fun a b => b + 2 ≤ a) := by
        have hlt : L.Pairwise (fun a b => b < a) := by
          exact (hsort.and hnd).imp (by intro a b ⟨h₁, h₂⟩; omega)
        refine List.pairwise_iff_get.mpr ?_
        intro i j hij
        have hij' := List.pairwise_iff_get.mp hlt i j hij
        have hj := (hmem _).mp (List.get_mem L j)
        have hi := (hmem _).mp (List.get_mem L i)
        by_contra he
        have e : L.get j + 1 = L.get i := by omega
        exact h ⟨_, hj, e ▸ hi⟩
      have htwo : ∀ k ∈ L, 2 ≤ k := fun k hk => ha k ((hmem k).mp hk)
      have hsum : (L.map Nat.fib).sum = n := by
        rw [← hs]
        change ((L.map Nat.fib : List ℕ) : Multiset ℕ).sum = (A.val.map Nat.fib).sum
        rw [← Multiset.map_coe, show (L : Multiset ℕ) = A.val from Finset.sort_eq _ _]
      have hz : L = Nat.zeckendorf n := by
        have hrep : L.IsZeckendorfRep := by
          apply List.Pairwise.isChain
          refine List.pairwise_append.mpr ⟨hgap, by simp, ?_⟩
          intro a ha b hb
          have hb0 : b = 0 := List.mem_singleton.mp hb
          simpa [hb0] using htwo a ha
        exact hsum ▸ (Nat.zeckendorf_sum_fib hrep).symm
      have hne : L ≠ [] := by
        intro hh
        simp [hh] at hsum
        omega
      have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
      let f (k : ℕ) : Fin L.length :=
        if hk : k ∈ L then Classical.choose (List.mem_iff_get.mp hk) else ⟨0, hpos⟩
      have hf (k : ℕ) (hk : k ∈ L) : L.get (f k) = k := by
        simpa only [f, dif_pos hk] using Classical.choose_spec (List.mem_iff_get.mp hk)
      have he (i : Fin L.length) :
          A.filter (fun k => f k = i) = {L.get i} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hk, rfl⟩
          exact (hf k ((hmem k).mpr hk)).symm
        · rintro rfl
          have hk := List.get_mem L i
          exact ⟨(hmem _).mp hk, (List.Nodup.get_inj_iff hnd).mp (hf _ hk)⟩
      rw [← hz]
      exact ⟨f, fun i => by rw [he i, Finset.sum_singleton]⟩

theorem OMA.solution : type_of% @OMA.S_mo_509920_c2.main := by
  classical
  intro n S hn hS hs
  let j (x : ℕ) := if hx : x ∈ S then Classical.choose (hS x hx) else 0
  have hj (x : ℕ) (hx : x ∈ S) : 2 ≤ j x ∧ x = Nat.fib (j x) := by
    simpa only [j, dif_pos hx] using Classical.choose_spec (hS x hx)
  have hsj : ∀ x ∈ S, ∀ y ∈ S, j x = j y → x = y := by
    intro x hx y hy e
    rw [(hj x hx).2, (hj y hy).2, e]
  let A := S.image j
  have hA : ∀ k ∈ A, 2 ≤ k := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    exact (hj x hx).1
  have hsum : ∑ k ∈ A, Nat.fib k = n := by
    rw [← hs, show A = S.image j from rfl, Finset.sum_image hsj]
    exact Finset.sum_congr rfl (fun x hx => (hj x hx).2.symm)
  obtain ⟨g, hg⟩ := blocks n hn A.card A rfl hA hsum
  refine ⟨fun x => g (j x), fun i => ?_⟩
  have he : A.filter (fun k => g k = i) =
      (S.filter (fun x => g (j x) = i)).image j := by
    ext k
    simp only [A, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hi⟩
      exact ⟨x, ⟨hx, hi⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hi⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hi⟩
  rw [← hg i, he, Finset.sum_image]
  · exact Finset.sum_congr rfl (fun x hx => (hj x (Finset.mem_filter.mp hx).1).2)
  · intro x hx y hy e
    exact hsj x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 e

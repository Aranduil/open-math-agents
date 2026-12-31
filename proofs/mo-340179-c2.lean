import OMAStatements.S_mo_340179_c2
import Mathlib

namespace OMA.P_mo_340179_c2

open Finset OMA.S_mo_340179_c2

/-! ### Part 1: Classification of `D(π) = 0` -/

private lemma revPerm_val {n : ℕ} (y : Fin n) : (Fin.revPerm y).val = n - 1 - y.val := by
  change n - (y.val + 1) = n - 1 - y.val; omega

private lemma delta_rev_eq {n : ℕ} (S : Finset (Fin n)) :
    delta (S.map Fin.revPerm.toEmbedding) = delta S := by
  unfold delta
  have h1 : ((S.map Fin.revPerm.toEmbedding).filter fun m =>
      ∀ m' ∈ S.map Fin.revPerm.toEmbedding, m'.val ≠ m.val + 1).card =
      (S.filter fun m => ∀ m' ∈ S, m'.val + 1 ≠ m.val).card := by
    refine Finset.card_bij (fun x _ => Fin.revPerm x) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_map, Equiv.coe_toEmbedding] at hx ⊢
      rcases hx with ⟨⟨a, ha, rfl⟩, hall⟩
      refine ⟨?_, fun m' hm' heq => ?_⟩
      · simpa using ha
      · apply hall (Fin.revPerm m') ⟨m', hm', rfl⟩
        have ha_inv : Fin.revPerm (Fin.revPerm a) = a := Fin.rev_rev a
        rw [ha_inv] at heq
        rw [revPerm_val m', revPerm_val a]; have := a.isLt; have := m'.isLt; omega
    · intro x1 _ x2 _ h; exact Fin.revPerm.injective h
    · intro a ha
      simp only [mem_filter] at ha
      refine ⟨Fin.revPerm a, ?_, by simp⟩
      simp only [mem_filter, mem_map, Equiv.coe_toEmbedding]
      refine ⟨⟨a, ha.1, rfl⟩, fun m' hm' heq => ?_⟩
      rcases hm' with ⟨b, hb, rfl⟩
      apply ha.2 b hb
      rw [revPerm_val b, revPerm_val a] at heq; have := a.isLt; have := b.isLt; omega
  rw [h1]
  -- Left endpoints of runs equal right endpoints of runs in `S`!
  let L := S.filter fun m => ∀ m' ∈ S, m'.val + 1 ≠ m.val
  let R := S.filter fun m => ∀ m' ∈ S, m'.val ≠ m.val + 1
  change L.card = R.card
  -- For any `n`, prove `#{m ∈ S | m-1 ∉ S} = #{m ∈ S | m+1 ∉ S}` by comparing transitions `(m ∈ S, m+1 ∈ S)`!
  have htr : ∀ (T : Finset (Fin n)),
      (T.filter fun m => ∀ m' ∈ T, m'.val + 1 ≠ m.val).card =
      (T.filter fun m => ∀ m' ∈ T, m'.val ≠ m.val + 1).card := by
    intro T
    have hL : (T.filter fun m => ∀ m' ∈ T, m'.val + 1 ≠ m.val).card +
        (T.filter fun m => ∃ m' ∈ T, m'.val + 1 = m.val).card = T.card := by
      have := Finset.card_filter_add_card_filter_not (s := T)
        (p := fun m => ∀ m' ∈ T, m'.val + 1 ≠ m.val)
      convert this using 3
      ext m; simp only [mem_filter]; constructor <;> rintro ⟨hm, h⟩ <;> exact ⟨hm, by simpa [not_forall] using h⟩
    have hR : (T.filter fun m => ∀ m' ∈ T, m'.val ≠ m.val + 1).card +
        (T.filter fun m => ∃ m' ∈ T, m'.val = m.val + 1).card = T.card := by
      have := Finset.card_filter_add_card_filter_not (s := T)
        (p := fun m => ∀ m' ∈ T, m'.val ≠ m.val + 1)
      convert this using 3
      ext m; simp only [mem_filter]; constructor <;> rintro ⟨hm, h⟩ <;> exact ⟨hm, by simpa [not_forall] using h⟩
    have hmid : (T.filter fun m => ∃ m' ∈ T, m'.val + 1 = m.val).card =
        (T.filter fun m => ∃ m' ∈ T, m'.val = m.val + 1).card := by
      refine Finset.card_bij (fun m hm => ⟨m.val - 1, by
        simp only [mem_filter] at hm; rcases hm.2 with ⟨m', _, h'⟩; omega⟩) ?_ ?_ ?_
      · intro m hm
        simp only [mem_filter] at hm ⊢
        rcases hm.2 with ⟨m', hm', h'⟩
        have hm'eq : (⟨m.val - 1, by omega⟩ : Fin n) = m' := Fin.ext (show m.val - 1 = m'.val by omega)
        exact ⟨hm'eq.symm ▸ hm', m, hm.1, show m.val = m.val - 1 + 1 by omega⟩
      · intro m1 h1 m2 h2 heq
        simp only [mem_filter] at h1 h2
        rcases h1.2 with ⟨a, _, ha⟩; rcases h2.2 with ⟨b, _, hb⟩
        have := congrArg Fin.val heq; simp only at this; exact Fin.ext (by omega)
      · intro b hb
        simp only [mem_filter] at hb
        rcases hb.2 with ⟨m, hm, hm'⟩
        refine ⟨m, ?_, Fin.ext (by dsimp only; omega)⟩
        simp only [mem_filter]
        exact ⟨hm, b, hb.1, by omega⟩
    omega
  exact htr S

private lemma zero_holey_iff {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    (∀ S : Finset (Fin n), delta (S.map π.toEmbedding) ≤ delta S) ↔
      π = 1 ∨ π = Fin.revPerm := by
  constructor
  · intro h
    by_cases hn1 : n = 1
    · subst hn1; left; ext i; have := i.isLt; have := (π i).isLt; omega
    · have hstep : ∀ i : ℕ, (hi : i + 1 < n) →
          (π ⟨i + 1, hi⟩).val = (π ⟨i, by omega⟩).val + 1 ∨
          (π ⟨i, by omega⟩).val = (π ⟨i + 1, hi⟩).val + 1 := by
        intro i hi
        let a : Fin n := ⟨i, by omega⟩
        let b : Fin n := ⟨i + 1, hi⟩
        have hdS : delta ({a, b} : Finset (Fin n)) = 1 := by
          unfold delta
          have hfilt : (({a, b} : Finset (Fin n)).filter fun m =>
              ∀ m' ∈ ({a, b} : Finset (Fin n)), m'.val ≠ m.val + 1) = {b} := by
            ext m
            simp only [mem_filter, mem_insert, mem_singleton, a, b]
            constructor
            · rintro ⟨rfl | rfl, hm⟩
              · exact absurd rfl (hm ⟨i + 1, hi⟩ (Or.inr rfl))
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, fun m' hm' => by rcases hm' with rfl | rfl <;> dsimp only [a, b] <;> omega⟩
          rw [hfilt, card_singleton]
        have hle := h {a, b}
        rw [hdS] at hle
        by_contra hno
        push Not at hno
        have hne : π a ≠ π b := fun heq => by
          have := π.injective heq; have := congrArg Fin.val this; simp only [a, b] at this; omega
        have hcard : delta (({a, b} : Finset (Fin n)).map π.toEmbedding) = 2 := by
          unfold delta
          have hfilt : ((({a, b} : Finset (Fin n)).map π.toEmbedding).filter fun m =>
              ∀ m' ∈ ({a, b} : Finset (Fin n)).map π.toEmbedding, m'.val ≠ m.val + 1) =
              {π a, π b} := by
            ext m
            simp only [mem_filter, mem_map, mem_insert, mem_singleton, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨⟨x, rfl | rfl, rfl⟩, _⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
            · intro hm
              refine ⟨?_, fun m' hm' => ?_⟩
              · rcases hm with rfl | rfl
                · exact ⟨a, Or.inl rfl, rfl⟩
                · exact ⟨b, Or.inr rfl, rfl⟩
              · rcases hm' with ⟨x, rfl | rfl, rfl⟩ <;> rcases hm with rfl | rfl <;>
                  intro heq <;> dsimp only [a, b] at heq hno <;> omega
          rw [hfilt, card_pair hne]
        omega
      rcases hstep 0 (by omega) with hup | hdn
      · left
        have hall : ∀ i : ℕ, (hi : i < n) → (π ⟨i, hi⟩).val = (π ⟨0, by omega⟩).val + i := by
          intro i
          induction i using Nat.strong_induction_on with
          | h i ih =>
            intro hi
            cases i with
            | zero => simp
            | succ i =>
              have hih := ih i (by omega) (by omega)
              rcases hstep i hi with hp | hm
              · omega
              · cases i with
                | zero => omega
                | succ j =>
                  have hprev := ih j (by omega) (by omega)
                  have heq : π ⟨j + 1 + 1, hi⟩ = π ⟨j, by omega⟩ := Fin.ext (by omega)
                  have := congrArg Fin.val (π.injective heq); simp only at this; omega
        have h0 : (π ⟨0, by omega⟩).val = 0 := by
          have := hall (n - 1) (by omega)
          have := (π ⟨n - 1, by omega⟩).isLt
          omega
        ext i; have h1 := hall i.val i.isLt; have h2 : (π ⟨i.val, i.isLt⟩).val = (π i).val := rfl; simp only [Equiv.Perm.one_apply]; omega
      · right
        have hall : ∀ i : ℕ, (hi : i < n) → (π ⟨i, hi⟩).val + i = (π ⟨0, by omega⟩).val := by
          intro i
          induction i using Nat.strong_induction_on with
          | h i ih =>
            intro hi
            cases i with
            | zero => simp
            | succ i =>
              have hih := ih i (by omega) (by omega)
              rcases hstep i hi with hp | hm
              · cases i with
                | zero => omega
                | succ j =>
                  have hprev := ih j (by omega) (by omega)
                  have heq : π ⟨j + 1 + 1, hi⟩ = π ⟨j, by omega⟩ := Fin.ext (by omega)
                  have := congrArg Fin.val (π.injective heq); simp only at this; omega
              · omega
        have h0 : (π ⟨0, by omega⟩).val = n - 1 := by
          have hsurj := π.surjective ⟨n - 1, by omega⟩
          rcases hsurj with ⟨x, hx⟩
          have h1 := hall x.val x.isLt
          have h2 : (π x).val = n - 1 := congrArg Fin.val hx
          have h3 := (π ⟨0, by omega⟩).isLt
          have h4 : (π ⟨x.val, x.isLt⟩).val = (π x).val := rfl
          omega
        ext i
        have h1 := hall i.val i.isLt
        have h2 : (π ⟨i.val, i.isLt⟩).val = (π i).val := rfl
        have hrev : (Fin.revPerm i).val = n - 1 - i.val := revPerm_val i
        have := i.isLt
        omega
  · rintro (rfl | rfl)
    · intro S; exact (congrArg delta (show S.map (1 : Equiv.Perm (Fin n)).toEmbedding = S by
        ext x; simp; rfl)).le
    · intro S; exact (delta_rev_eq S).le

private lemma countD_zero_one : countD 1 0 = 1 := by
  unfold countD
  have hf : (Finset.univ.filter fun π : Equiv.Perm (Fin 1) =>
      ∀ S : Finset (Fin 1), delta (S.map π.toEmbedding) ≤ delta S + 0) = {1} := by
    ext π; simp only [mem_filter, mem_univ, true_and, add_zero, mem_singleton]
    rw [zero_holey_iff (by omega)]
    have : Fin.revPerm = (1 : Equiv.Perm (Fin 1)) := by
      ext i; have hi := i.isLt; rw [revPerm_val i]; change 1 - 1 - i.val = i.val; omega
    rw [this, or_self]
  rw [hf, card_singleton]

private lemma countD_zero_ge_two (n : ℕ) (hn : 2 ≤ n) : countD n 0 = 2 := by
  unfold countD
  have hf : (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
      ∀ S : Finset (Fin n), delta (S.map π.toEmbedding) ≤ delta S + 0) = {1, Fin.revPerm} := by
    ext π; simp only [mem_filter, mem_univ, true_and, add_zero, mem_insert, mem_singleton]
    exact zero_holey_iff (by omega) π
  rw [hf, card_pair]
  intro heq
  have := congrArg (fun p : Equiv.Perm (Fin n) => (p ⟨0, by omega⟩).val) heq
  simp [Fin.revPerm, Fin.val_rev] at this
  omega

/-! ### Part 2: Exponential upper bound `countD n k ≤ n * 2^n * (n^2 + 1)^(22 * (k + 1))` -/

private def cycShift (n : ℕ) (hn : 1 ≤ n) : Equiv.Perm (Fin n) :=
  letI : NeZero n := ⟨by omega⟩
  { toFun := fun i => i + 1
    invFun := fun i => i - 1
    left_inv := fun i => by simp
    right_inv := fun i => by simp }

private def deltaCyc {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) : ℕ :=
  (S.filter fun m => cycShift n hn m ∉ S).card

private lemma cycShift_val {n : ℕ} (hn : 1 ≤ n) (m : Fin n) :
    (cycShift n hn m).val = if m.val + 1 < n then m.val + 1 else 0 := by
  let : NeZero n := ⟨by omega⟩
  change (m + (1 : Fin n)).val = _
  rw [Fin.val_add]
  by_cases hn1 : n = 1
  · subst hn1; simp
  · have h1 : (1 : Fin n).val = 1 := by
      change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : m.val + 1 = n := by omega
      rw [this, Nat.mod_self]

private lemma cycShift_ne_self {n : ℕ} (hn : 2 ≤ n) (m : Fin n) :
    cycShift n (by omega) m ≠ m := by
  intro h; have := congrArg Fin.val h; rw [cycShift_val] at this; split_ifs at this <;> omega

private lemma cycShift_ne_inv {n : ℕ} (hn : 3 ≤ n) (m : Fin n) :
    cycShift n (by omega) m ≠ (cycShift n (by omega))⁻¹ m := by
  intro h
  have h2 : cycShift n (by omega) (cycShift n (by omega) m) = m := by
    have := congrArg (cycShift n (by omega)) h
    simpa using this
  have := congrArg Fin.val h2
  rw [cycShift_val, cycShift_val] at this
  split_ifs at this <;> omega

private lemma deltaCyc_le_delta_add_one {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) :
    deltaCyc hn S ≤ delta S + 1 := by
  unfold deltaCyc delta
  have hsub : (S.filter fun m => cycShift n hn m ∉ S) ⊆
      (S.filter fun m => ∀ m' ∈ S, m'.val ≠ m.val + 1) ∪ {⟨n - 1, by omega⟩} := by
    intro m hm
    simp only [mem_filter, mem_union, mem_singleton] at hm ⊢
    by_cases hlt : m.val + 1 < n
    · left; refine ⟨hm.1, fun m' hm' heq => hm.2 ?_⟩
      have hv := cycShift_val hn m
      rw [if_pos hlt] at hv
      have : m' = cycShift n hn m := Fin.ext (by omega)
      exact this ▸ hm'
    · right; exact Fin.ext (by dsimp only; omega)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by simp))

private lemma delta_le_deltaCyc_add_one {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) :
    delta S ≤ deltaCyc hn S + 1 := by
  unfold delta deltaCyc
  have hsub : (S.filter fun m => ∀ m' ∈ S, m'.val ≠ m.val + 1) ⊆
      (S.filter fun m => cycShift n hn m ∉ S) ∪ {⟨n - 1, by omega⟩} := by
    intro m hm
    simp only [mem_filter, mem_union, mem_singleton] at hm ⊢
    by_cases hlt : m.val + 1 < n
    · left; refine ⟨hm.1, fun hmem => hm.2 (cycShift n hn m) hmem ?_⟩
      rw [cycShift_val hn m, if_pos hlt]
    · right; exact Fin.ext (by dsimp only; omega)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by simp))

private lemma bad_bound {n k : ℕ} (hn : 3 ≤ n) (π : Equiv.Perm (Fin n))
    (hπ : ∀ S : Finset (Fin n), delta (S.map π.toEmbedding) ≤ delta S + k) :
    let σ := cycShift n (by omega)
    let φ := π⁻¹ * σ * π
    (Finset.univ.filter fun m : Fin n => φ m ≠ σ m ∧ φ m ≠ σ⁻¹ m).card ≤ 22 * (k + 2) := by
  classical
  let σ : Equiv.Perm (Fin n) := cycShift n (by omega)
  let φ : Equiv.Perm (Fin n) := π⁻¹ * σ * π
  have hφ_ne_self : ∀ m : Fin n, φ m ≠ m := fun m heq => by
    have : σ (π m) = π m := by
      have := congrArg π heq
      simpa [φ, Equiv.Perm.mul_apply] using this
    exact cycShift_ne_self (by omega) (π m) this
  let bad : Finset (Fin n) := Finset.univ.filter fun m => φ m ≠ σ m ∧ φ m ≠ σ⁻¹ m
  let isValid : Fin n → Prop := fun a =>
    φ a ≠ σ a ∧ φ (σ a) ≠ a
  let valid : Finset (Fin n) := Finset.univ.filter isValid
  have hbad_sub : bad ⊆ valid ∪ valid.image σ := by
    intro m hm
    simp only [bad, mem_filter, mem_univ, true_and] at hm
    simp only [mem_union, mem_image, valid, mem_filter, mem_univ, true_and, isValid]
    by_cases h1 : φ (σ m) = m
    · right
      refine ⟨σ⁻¹ m, ⟨?_, ?_⟩, by simp⟩
      · intro h2
        have h3 : φ (σ⁻¹ m) = m := by simpa using h2
        have heq : σ⁻¹ m = σ m := φ.injective (h3.trans h1.symm)
        exact cycShift_ne_inv hn m heq.symm
      · intro h2
        have : φ m = σ⁻¹ m := by simpa using h2
        exact hm.2 this
    · left; exact ⟨hm.1, h1⟩
  have hbad_le : bad.card ≤ 2 * valid.card := by
    calc bad.card ≤ (valid ∪ valid.image σ).card := Finset.card_le_card hbad_sub
      _ ≤ valid.card + (valid.image σ).card := Finset.card_union_le _ _
      _ ≤ valid.card + valid.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * valid.card := by omega
  -- Greedy independent packing in `valid` avoiding the 11-element forbidden neighborhood!
  let forbid : Fin n → Finset (Fin n) := fun a =>
    {σ⁻¹ a, a, σ a, φ⁻¹ a, σ⁻¹ (φ⁻¹ a), φ⁻¹ (σ a), σ⁻¹ (φ⁻¹ (σ a)),
      φ a, σ⁻¹ (φ a), φ (σ a), σ⁻¹ (φ (σ a))}
  have hforb_card : ∀ a : Fin n, (forbid a).card ≤ 11 := fun a => by
    unfold forbid
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  have hpack : ∀ (rem : Finset (Fin n)),
      ∃ chosen : Finset (Fin n),
        chosen ⊆ rem ∧
        (∀ a ∈ chosen, ∀ b ∈ chosen, a ≠ b → b ∉ forbid a) ∧
        rem.card ≤ 11 * chosen.card := by
    intro rem
    induction hcard : rem.card using Nat.strong_induction_on generalizing rem with
    | h c ih =>
      by_cases hemp : rem = ∅
      · subst hemp; exact ⟨∅, Finset.empty_subset _, fun _ h => by simp at h, by simp [← hcard]⟩
      · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        let rem' := rem \ forbid a
        have ha_forb : a ∈ forbid a := by
          simp only [forbid, mem_insert, mem_singleton, true_or, or_true]
        have hlt : rem'.card < c := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h ▸ ha)).2 ha_forb⟩)
        obtain ⟨ch', hsub', hsep', hle'⟩ := ih rem'.card hlt rem' rfl
        refine ⟨insert a ch', ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ha
          · exact (Finset.mem_sdiff.mp (hsub' hx')).1
        · intro x hx y hy hne
          rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact absurd rfl hne
          · exact (Finset.mem_sdiff.mp (hsub' hy')).2
          · intro hmem
            -- Check `forbid` is symmetric!
            have hsym : x ∈ forbid y := by
              simp only [forbid, mem_insert, mem_singleton] at hmem ⊢
              rcases hmem with h | h | h | h | h | h | h | h | h | h | h
              · right; right; left; simp [h]
              · right; left; exact h.symm
              · left; simp [h]
              · right; right; right; right; right; right; right; left; simp [h]
              · right; right; right; right; right; right; right; right; right; left
                have := congrArg (fun t => φ (σ t)) h; simpa using this.symm
              · right; right; right; right; right; right; right; right; left
                have := congrArg (fun t => σ⁻¹ (φ t)) h; simpa using this.symm
              · right; right; right; right; right; right; right; right; right; right
                have := congrArg (fun t => σ⁻¹ (φ (σ t))) h; simpa using this.symm
              · right; right; right; left; simp [h]
              · right; right; right; right; right; left
                have := congrArg (fun t => φ⁻¹ (σ t)) h; simpa using this.symm
              · right; right; right; right; left
                have := congrArg (fun t => σ⁻¹ (φ⁻¹ t)) h; simpa using this.symm
              · right; right; right; right; right; right; left
                have := congrArg (fun t => σ⁻¹ (φ⁻¹ (σ t))) h; simpa using this.symm
            exact (Finset.mem_sdiff.mp (hsub' hx')).2 hsym
          · exact hsep' x hx' y hy' hne
        · have hdisj : a ∉ ch' := fun h => (Finset.mem_sdiff.mp (hsub' h)).2 ha_forb
          rw [Finset.card_insert_of_notMem hdisj]
          have hrem_sub : rem ⊆ rem' ∪ forbid a := fun x hx => by
            by_cases hxa : x ∈ forbid a
            · exact Finset.mem_union_right _ hxa
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxa⟩)
          have h1 : rem.card ≤ rem'.card + (forbid a).card :=
            (Finset.card_le_card hrem_sub).trans (Finset.card_union_le _ _)
          have h2 := hforb_card a
          omega
  obtain ⟨chosen, hsub, hsep, hle_valid⟩ := hpack valid
  -- Construct `S = chosen ∪ chosen.image σ`.
  let S : Finset (Fin n) := chosen ∪ chosen.image σ
  have hdisj_ch : Disjoint chosen (chosen.image σ) := Finset.disjoint_left.mpr fun x hx him => by
    rcases Finset.mem_image.mp him with ⟨y, hy, rfl⟩
    by_cases heq : y = σ y
    · exact cycShift_ne_self (by omega) y heq.symm
    · exact hsep y hy (σ y) hx heq (by simp [forbid])
  have hS_card : S.card = 2 * chosen.card := by
    rw [Finset.card_union_of_disjoint hdisj_ch, Finset.card_image_of_injective _ σ.injective]; omega
  have hδS : deltaCyc (by omega) S ≤ chosen.card := by
    unfold deltaCyc
    have hsub_f : (S.filter fun m => σ m ∉ S) ⊆ chosen.image σ := by
      intro m hm
      simp only [S, mem_filter, mem_union] at hm
      rcases hm.1 with h1 | h2
      · exact absurd (Or.inr (Finset.mem_image_of_mem σ h1)) hm.2
      · exact h2
    exact (Finset.card_le_card hsub_f).trans (Finset.card_image_le)
  have hφ_disj : ∀ x ∈ S, φ x ∉ S := by
    intro x hx hmem
    simp only [S, mem_union, mem_image] at hx hmem
    have mem_chosen_val : ∀ a ∈ chosen, isValid a := fun a ha => (Finset.mem_filter.mp (hsub ha)).2
    rcases hx with hx | ⟨a, ha, rfl⟩ <;> rcases hmem with hmem | ⟨b, hb, hbeq⟩
    · by_cases hab : x = φ x
      · exact hφ_ne_self x hab.symm
      · exact hsep x hx (φ x) hmem hab (by simp [forbid])
    · by_cases hab : x = b
      · subst hab; exact (mem_chosen_val x hx).1 hbeq.symm
      · exact hsep x hx b hb hab (by
          simp only [forbid, mem_insert, mem_singleton]
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))
          exact (σ.symm_apply_apply b).symm.trans (congrArg σ.symm hbeq))
    · by_cases hab : a = φ (σ a)
      · exact hφ_ne_self (σ a) (by
          exact ((mem_chosen_val a ha).2 hab.symm).elim)
      · exact hsep a ha (φ (σ a)) hmem hab (by simp [forbid])
    · by_cases hab : a = b
      · subst hab; exact hφ_ne_self (σ a) hbeq.symm
      · exact hsep a ha b hb hab (by
          simp only [forbid, mem_insert, mem_singleton]
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))))))
          exact (σ.symm_apply_apply b).symm.trans (congrArg σ.symm hbeq))
  have hδπS : deltaCyc (by omega) (S.map π.toEmbedding) = S.card := by
    unfold deltaCyc
    have heq : ((S.map π.toEmbedding).filter fun m => σ m ∉ S.map π.toEmbedding) =
        S.map π.toEmbedding := by
      refine Finset.filter_true_of_mem fun m hm hmem => ?_
      simp only [mem_map, Equiv.coe_toEmbedding] at hm hmem
      rcases hm with ⟨x, hx, rfl⟩
      rcases hmem with ⟨y, hy, hy_eq⟩
      have : φ x = y := by
        have := congrArg π.symm hy_eq
        simpa [φ, Equiv.Perm.mul_apply] using this.symm
      exact hφ_disj x hx (this ▸ hy)
    rw [heq, Finset.card_map]
  have hstep1 := deltaCyc_le_delta_add_one (by omega) (S.map π.toEmbedding)
  have hstep2 := hπ S
  have hstep3 := delta_le_deltaCyc_add_one (by omega) S
  have hr_le : chosen.card ≤ k + 2 := by omega
  change bad.card ≤ 22 * (k + 2)
  omega

private lemma sum_geom_le (x V : ℕ) :
    ∑ j ∈ Finset.range (V + 1), x ^ j ≤ (x + 1) ^ V := by
  induction V with
  | zero => simp
  | succ V ih =>
    rw [Finset.sum_range_succ', pow_zero, pow_succ']
    calc (∑ k ∈ Finset.range (V + 1), x ^ (k + 1)) + 1
        = x * (∑ k ∈ Finset.range (V + 1), x ^ k) + 1 := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => pow_succ' x k
      _ ≤ x * (x + 1) ^ V + (x + 1) ^ V :=
          Nat.add_le_add (Nat.mul_le_mul_left x ih) (Nat.one_le_pow V (x + 1) (by omega))
      _ = (x + 1) * (x + 1) ^ V := by ring

private lemma card_conj_fiber {n : ℕ} (hn : 1 ≤ n) (φ₀ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
      π⁻¹ * cycShift n hn * π = φ₀).card ≤ n := by
  let σ := cycShift n hn
  by_cases hemp : (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π⁻¹ * σ * π = φ₀) = ∅
  · rw [hemp]; simp
  · obtain ⟨π₀, hπ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    simp only [mem_filter, mem_univ, true_and] at hπ₀
    have hcomm_det : ∀ τ : Equiv.Perm (Fin n), τ * σ = σ * τ →
        ∀ i : Fin n, τ i = (σ^[i.val]) (τ ⟨0, by omega⟩) := by
      intro τ hτ i
      have hpow : ∀ t : ℕ, τ ((σ^[t]) ⟨0, by omega⟩) = (σ^[t]) (τ ⟨0, by omega⟩) := by
        intro t; induction t with
        | zero => rfl
        | succ t ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
          exact congrFun (congrArg DFunLike.coe hτ) ((σ^[t]) ⟨0, by omega⟩)
      have hval_iter : ∀ t : ℕ, t < n → ((σ^[t]) ⟨0, by omega⟩).val = t := by
        intro t; induction t with
        | zero => intro _; rfl
        | succ t ih =>
          intro ht
          rw [Function.iterate_succ_apply', cycShift_val hn, ih (by omega), if_pos ht]
      have hi : (σ^[i.val]) ⟨0, by omega⟩ = i := Fin.ext (hval_iter i.val i.isLt)
      conv_lhs => rw [← hi]
      exact hpow i.val
    have hinj : Set.InjOn (fun π : Equiv.Perm (Fin n) => (π * π₀⁻¹) ⟨0, by omega⟩)
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π⁻¹ * σ * π = φ₀ : Finset (Equiv.Perm (Fin n))) := by
      intro π₁ h1 π₂ h2 heq
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at h1 h2
      have hcomm : ∀ π : Equiv.Perm (Fin n), π⁻¹ * σ * π = φ₀ → (π * π₀⁻¹) * σ = σ * (π * π₀⁻¹) := by
        intro π hπ
        have h : π⁻¹ * σ * π = π₀⁻¹ * σ * π₀ := hπ.trans hπ₀.symm
        calc π * π₀⁻¹ * σ = π * (π₀⁻¹ * σ * π₀) * π₀⁻¹ := by group
          _ = π * (π⁻¹ * σ * π) * π₀⁻¹ := by rw [← h]
          _ = σ * (π * π₀⁻¹) := by group
      have ht : π₁ * π₀⁻¹ = π₂ * π₀⁻¹ := by
        ext i
        rw [hcomm_det _ (hcomm π₁ h1) i, hcomm_det _ (hcomm π₂ h2) i]
        exact congrArg (fun x => ((σ^[i.val]) x).val) heq
      calc π₁ = (π₁ * π₀⁻¹) * π₀ := by group
        _ = (π₂ * π₀⁻¹) * π₀ := by rw [ht]
        _ = π₂ := by group
    calc (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π⁻¹ * σ * π = φ₀).card
        = ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => π⁻¹ * σ * π = φ₀).image
            fun π => (π * π₀⁻¹) ⟨0, by omega⟩).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp

private lemma card_perm_bad_le {n V : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun φ : Equiv.Perm (Fin n) =>
      (Finset.univ.filter fun m : Fin n => φ m ≠ cycShift n hn m ∧ φ m ≠ (cycShift n hn)⁻¹ m).card ≤ V).card ≤
      2 ^ n * (n ^ 2 + 1) ^ V := by
  classical
  let σ := cycShift n hn
  let good := Finset.univ.filter fun φ : Equiv.Perm (Fin n) =>
    (Finset.univ.filter fun m : Fin n => φ m ≠ σ m ∧ φ m ≠ σ⁻¹ m).card ≤ V
  let enc : Equiv.Perm (Fin n) → Finset (Fin n) × (Fin n → Fin n) × (Fin n → Bool) := fun φ =>
    let B := Finset.univ.filter fun m : Fin n => φ m ≠ σ m ∧ φ m ≠ σ⁻¹ m
    (B, fun m => if m ∈ B then φ m else ⟨0, by omega⟩, fun m => decide (φ m = σ m))
  let target : Finset (Finset (Fin n) × (Fin n → Fin n) × (Fin n → Bool)) :=
    (Finset.range (V + 1)).biUnion fun j =>
      ((Finset.univ : Finset (Fin n)).powersetCard j).biUnion fun B =>
        (Finset.univ.filter fun f : Fin n → Fin n => ∀ m, m ∉ B → f m = ⟨0, by omega⟩).biUnion fun f =>
          Finset.univ.image fun g : Fin n → Bool => (B, f, g)
  have hmap : ∀ φ ∈ good, enc φ ∈ target := by
    intro φ hφ
    simp only [good, mem_filter, mem_univ, true_and] at hφ
    simp only [target, mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and,
      mem_filter, mem_univ, mem_image, enc]
    let B0 : Finset (Fin n) := Finset.univ.filter fun m : Fin n => φ m ≠ σ m ∧ φ m ≠ σ⁻¹ m
    have hB0 : B0.card ≤ V := hφ
    refine ⟨B0.card, by omega, B0, rfl,
      fun m => if m ∈ B0 then φ m else ⟨0, by omega⟩, fun m hm => if_neg hm,
      fun m => decide (φ m = σ m), ?_⟩
    exact Prod.ext rfl (Prod.ext (funext fun m => by simp only [B0, mem_filter, mem_univ, true_and]) rfl)
  have hinj : Set.InjOn enc good := by
    intro φ₁ _ φ₂ _ heq
    simp only [enc, Prod.mk.injEq] at heq
    rcases heq with ⟨hB, hf, hg⟩
    ext m
    by_cases hm : m ∈ Finset.univ.filter fun m : Fin n => φ₁ m ≠ σ m ∧ φ₁ m ≠ σ⁻¹ m
    · have hfm := congrFun hf m
      rw [if_pos hm, ← hB, if_pos hm] at hfm
      exact congrArg Fin.val hfm
    · have hm2 : m ∉ Finset.univ.filter fun m : Fin n => φ₂ m ≠ σ m ∧ φ₂ m ≠ σ⁻¹ m := hB ▸ hm
      simp only [mem_filter, mem_univ, true_and, not_and_or, not_not] at hm hm2
      have hgm := congrFun hg m
      rcases hm with h1 | h1
      · have : decide (φ₂ m = σ m) = true := hgm ▸ decide_eq_true h1
        rw [h1, of_decide_eq_true this]
      · rcases hm2 with h2 | h2
        · have : decide (φ₁ m = σ m) = true := hgm.symm ▸ decide_eq_true h2
          rw [of_decide_eq_true this, h2]
        · rw [h1, h2]
  have hcard_target : target.card ≤ 2 ^ n * (n ^ 2 + 1) ^ V := by
    calc target.card
        ≤ ∑ j ∈ Finset.range (V + 1),
            (((Finset.univ : Finset (Fin n)).powersetCard j).biUnion fun B =>
              (Finset.univ.filter fun f : Fin n → Fin n => ∀ m, m ∉ B → f m = ⟨0, by omega⟩).biUnion fun f =>
                Finset.univ.image fun g : Fin n → Bool => (B, f, g)).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range (V + 1),
            ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
              ∑ f ∈ Finset.univ.filter fun f : Fin n → Fin n => ∀ m, m ∉ B → f m = ⟨0, by omega⟩,
                (Finset.univ.image fun g : Fin n → Bool => (B, f, g)).card :=
          Finset.sum_le_sum fun j _ =>
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
      _ ≤ ∑ j ∈ Finset.range (V + 1),
            ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
              (Finset.univ.filter fun f : Fin n → Fin n => ∀ m, m ∉ B → f m = ⟨0, by omega⟩).card * 2 ^ n := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun B _ => ?_
          calc _ ≤ ∑ _f ∈ Finset.univ.filter fun f : Fin n → Fin n => ∀ m, m ∉ B → f m = ⟨0, by omega⟩,
                  (Finset.univ : Finset (Fin n → Bool)).card :=
                Finset.sum_le_sum fun _ _ => Finset.card_image_le
            _ = _ := by simp
      _ ≤ ∑ j ∈ Finset.range (V + 1), (n.choose j) * (n ^ j * 2 ^ n) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hfcard : ∀ B ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
              (Finset.univ.filter fun f : Fin n → Fin n => ∀ m, m ∉ B → f m = ⟨0, by omega⟩).card = n ^ j := by
            intro B hB
            have hBc : B.card = j := (Finset.mem_powersetCard.mp hB).2
            have heq : (Finset.univ.filter fun f : Fin n → Fin n => ∀ m, m ∉ B → f m = ⟨0, by omega⟩).card =
                Fintype.card (B → Fin n) := by
              refine Finset.card_bij (fun f _ x => f x.1) ?_ ?_ ?_
              · intro _ _; simp
              · intro f1 h1 f2 h2 h
                simp only [mem_filter, mem_univ, true_and] at h1 h2
                funext m
                by_cases hm : m ∈ B
                · exact congrFun h ⟨m, hm⟩
                · rw [h1 m hm, h2 m hm]
              · intro g _
                refine ⟨fun m => if hm : m ∈ B then g ⟨m, hm⟩ else ⟨0, by omega⟩, ?_, ?_⟩
                · simp only [mem_filter, mem_univ, true_and]; intro m hm; simp [hm]
                · funext ⟨m, hm⟩; simp [hm]
            rw [heq, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hBc]
          have hsum_eq : ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
                (Finset.univ.filter fun f : Fin n → Fin n => ∀ m, m ∉ B → f m = ⟨0, by omega⟩).card * 2 ^ n =
                n.choose j * (n ^ j * 2 ^ n) := by
            calc ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
                  (Finset.univ.filter fun f : Fin n → Fin n => ∀ m, m ∉ B → f m = ⟨0, by omega⟩).card * 2 ^ n
                = ∑ _B ∈ (Finset.univ : Finset (Fin n)).powersetCard j, n ^ j * 2 ^ n :=
                  Finset.sum_congr rfl fun B hB => by rw [hfcard B hB]
              _ = n.choose j * (n ^ j * 2 ^ n) := by simp [Finset.card_powersetCard]
          exact hsum_eq.le
      _ ≤ ∑ j ∈ Finset.range (V + 1), 2 ^ n * (n ^ 2) ^ j := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hch : n.choose j ≤ n ^ j := by
            have := Nat.descFactorial_eq_factorial_mul_choose n j
            have hd : n.descFactorial j ≤ n ^ j := Nat.descFactorial_le_pow n j
            have hfac : 1 ≤ j.factorial := Nat.factorial_pos j
            nlinarith
          calc n.choose j * (n ^ j * 2 ^ n) = 2 ^ n * (n.choose j * n ^ j) := by ring
            _ ≤ 2 ^ n * (n ^ j * n ^ j) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hch)
            _ = 2 ^ n * (n ^ 2) ^ j := by rw [← pow_mul, ← pow_add]; congr 2; omega
      _ = 2 ^ n * ∑ j ∈ Finset.range (V + 1), (n ^ 2) ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 ^ n * (n ^ 2 + 1) ^ V := Nat.mul_le_mul_left _ (sum_geom_le (n ^ 2) V)
  calc good.card = (good.image enc).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ target.card := Finset.card_le_card fun _ hx => by
      rcases Finset.mem_image.mp hx with ⟨φ, hφ, rfl⟩; exact hmap φ hφ
    _ ≤ 2 ^ n * (n ^ 2 + 1) ^ V := hcard_target

private lemma countD_upper (n k : ℕ) (hn : 1 ≤ n) :
    countD n k ≤ n * 2 ^ n * (n ^ 2 + 1) ^ (22 * (k + 2)) := by
  by_cases hn3 : 3 ≤ n
  · unfold countD
    let σ := cycShift n hn
    let V := 22 * (k + 2)
    let src := Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
      ∀ S : Finset (Fin n), delta (S.map π.toEmbedding) ≤ delta S + k
    let good := Finset.univ.filter fun φ : Equiv.Perm (Fin n) =>
      (Finset.univ.filter fun m : Fin n => φ m ≠ σ m ∧ φ m ≠ σ⁻¹ m).card ≤ V
    have hsub : src ⊆ good.biUnion fun φ => Finset.univ.filter fun π : Equiv.Perm (Fin n) => π⁻¹ * σ * π = φ := by
      intro π hπ
      simp only [src, mem_filter, mem_univ, true_and] at hπ
      simp only [mem_biUnion, good, mem_filter, mem_univ, true_and]
      exact ⟨π⁻¹ * σ * π, bad_bound hn3 π hπ, rfl⟩
    calc src.card
        ≤ ∑ φ ∈ good, (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π⁻¹ * σ * π = φ).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _φ ∈ good, n := Finset.sum_le_sum fun φ _ => card_conj_fiber hn φ
      _ = good.card * n := by simp
      _ ≤ (2 ^ n * (n ^ 2 + 1) ^ V) * n := Nat.mul_le_mul_right n (card_perm_bad_le hn)
      _ = n * 2 ^ n * (n ^ 2 + 1) ^ V := by ring
  · have htriv : countD n k ≤ n.factorial := by
      unfold countD
      exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp [Fintype.card_perm])
    have : n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl
    · calc countD 1 k ≤ 1 := htriv
        _ = 1 := rfl
        _ ≤ 1 * 2 ^ 1 * (1 ^ 2 + 1) ^ (22 * (k + 2)) := by
          have h1 : 1 ≤ (1 ^ 2 + 1) ^ (22 * (k + 2)) := Nat.one_le_pow _ _ (by omega)
          nlinarith
    · calc countD 2 k ≤ 2 := htriv
        _ ≤ 2 * 2 ^ 2 * (2 ^ 2 + 1) ^ (22 * (k + 2)) := by
          have h1 : 1 ≤ (2 ^ 2 + 1) ^ (22 * (k + 2)) := Nat.one_le_pow _ _ (by omega)
          nlinarith

end OMA.P_mo_340179_c2

theorem OMA.solution : type_of% @OMA.S_mo_340179_c2.main :=
  ⟨fun _ hn π => OMA.P_mo_340179_c2.zero_holey_iff hn π,
   ⟨OMA.P_mo_340179_c2.countD_zero_one, OMA.P_mo_340179_c2.countD_zero_ge_two⟩,
   OMA.P_mo_340179_c2.countD_upper⟩
